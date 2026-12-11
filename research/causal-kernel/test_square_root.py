import unittest
import numpy as np
from kernel import direct
from recurrence import power_mixture,recurrent_attention
from square_root import square_root_attention,SquareRootMemory


class SquareRootTests(unittest.TestCase):
    def test_signed_values_match_direct(self):
        rng=np.random.default_rng(99)
        n,d,m=67,5,3
        q=rng.normal(size=(n,d))+1j*rng.normal(size=(n,d))
        k=rng.normal(size=(n,d))+1j*rng.normal(size=(n,d))
        v=rng.normal(size=(n,m))
        a,w=power_mixture(n,8.,1e-5)
        g=(a[None,:]**np.arange(n)[:,None])@w
        y,_=square_root_attention(q,k,v,a,w)
        np.testing.assert_allclose(y,direct(q,k,v,g),atol=1e-12)
        z,_=square_root_attention(q[:23],k[:23],v[:23],a,w)
        np.testing.assert_array_equal(y[:23],z)

    def test_small_overlap(self):
        n=37
        q=np.tile([1.,1.],(n,1)).astype(complex)
        k=np.tile([1.,-1.+1e-8],(n,1)).astype(complex)
        v=np.tile([.5,-.75],(n,1))
        a,w=power_mixture(n,8.,1e-5)
        g=(a[None,:]**np.arange(n)[:,None])@w
        eps=1e-24
        _,old=recurrent_attention(q,k,v,a,w,eps=eps)
        self.assertEqual(old['guard_rows'],n)
        y,_=square_root_attention(q,k,v,a,w,eps=eps)
        np.testing.assert_allclose(y,direct(q,k,v,g,eps=eps),atol=2e-6,rtol=0)

    def test_factor_gram(self):
        rng=np.random.default_rng(100)
        n,d,m=17,3,2
        k=rng.normal(size=(n,d))+1j*rng.normal(size=(n,d))
        v=rng.normal(size=(n,m))
        a=np.array([.25,.98]); w=np.array([.3,.7])
        mem=SquareRootMemory(d,m,a,w)
        for i in range(n):
            mem.step(k[i],k[i],v[i])
        c=np.column_stack((np.ones(n),np.maximum(v,0),np.maximum(-v,0)))
        expected=np.einsum('rt,tc,ti,tj->rcij',a[:,None]**np.arange(n-1,-1,-1),c,k,k.conj())
        np.testing.assert_allclose(mem.factors.conj().swapaxes(-1,-2)@mem.factors,expected,atol=1e-12)

    def test_invalid_decay(self):
        with self.assertRaises(ValueError):
            SquareRootMemory(2,1,np.array([1.1]),np.array([1.]))
