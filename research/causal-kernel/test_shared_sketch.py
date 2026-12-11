import unittest
import numpy as np
from kernel import direct
from recurrence import power_mixture
from shared_sketch import SharedMemory, shared_attention, local_loss_budget


class SharedSketchTests(unittest.TestCase):
    def test_projection_loss_is_indefinite(self):
        matrix=np.array([[1.,1.],[1.,1.]])
        lower,upper=local_loss_budget(matrix)
        loss=matrix-np.diag([1.,0.])
        ev=np.linalg.eigvalsh(loss)
        self.assertLess(float(ev[0]),0.)
        np.testing.assert_allclose([-lower,upper],ev,atol=1e-14)

    def test_dense_two_sided_invariant(self):
        rng=np.random.default_rng(42)
        d,m,r=6,2,2
        a,w=np.array([.3,.97]),np.array([.2,.8])
        mem=SharedMemory(d,m,a,w,r)
        exact=np.zeros((len(a),1+2*m,d,d),complex)
        for _ in range(25):
            k=rng.normal(size=d)+1j*rng.normal(size=d)
            v=rng.normal(size=m)
            c=np.r_[1.,np.maximum(v,0),np.maximum(-v,0)]
            exact=a[:,None,None,None]*exact+c[None,:,None,None]*np.outer(k,k.conj())
            mem.step(k,k,v)
            np.testing.assert_allclose(mem.basis.conj().T@mem.basis,np.eye(r),atol=1e-12)
            actual=mem.basis@mem.state@mem.basis.conj().T
            ev=np.linalg.eigvalsh(exact-actual)
            self.assertTrue(np.all(ev[...,0]>=-mem.lower-1e-10))
            self.assertTrue(np.all(ev[...,-1]<=mem.upper+1e-10))
            self.assertGreaterEqual(float(np.linalg.eigvalsh(mem.state).min()),-1e-10)

    def test_output_enclosure_and_prefix(self):
        rng=np.random.default_rng(43)
        n,d,m=59,7,3
        q=rng.normal(size=(n,d))+1j*rng.normal(size=(n,d))
        k=rng.normal(size=(n,d))+1j*rng.normal(size=(n,d))
        v=rng.normal(size=(n,m))
        a,w=power_mixture(n,8.,1e-5)
        g=(a[None,:]**np.arange(n)[:,None])@w
        ref=direct(q,k,v,g)
        for r in (3,d):
            y,lo,hi,_=shared_attention(q,k,v,a,w,r)
            self.assertTrue(np.all(lo<=ref+1e-10))
            self.assertTrue(np.all(hi>=ref-1e-10))
            z,l,h,_=shared_attention(q[:23],k[:23],v[:23],a,w,r)
            for x1,x2 in ((y,z),(lo,l),(hi,h)):
                np.testing.assert_array_equal(x1[:23],x2)
            if r==d:
                np.testing.assert_allclose(y,ref,atol=1e-12)
                np.testing.assert_allclose(lo,hi,atol=1e-12)

    def test_exact_low_rank(self):
        rng=np.random.default_rng(44)
        n,d,m=30,5,2
        k=np.zeros((n,d),complex)
        k[:,:2]=rng.normal(size=(n,2))+1j*rng.normal(size=(n,2))
        q=rng.normal(size=(n,d))+1j*rng.normal(size=(n,d))
        v=rng.normal(size=(n,m))
        a,w=np.array([.4,.95]),np.array([.3,.7])
        g=(a[None,:]**np.arange(n)[:,None])@w
        y,lo,hi,_=shared_attention(q,k,v,a,w,2)
        np.testing.assert_allclose(y,direct(q,k,v,g),atol=1e-12)
        np.testing.assert_allclose(lo,hi,atol=1e-12)

    def test_invalid_rank(self):
        with self.assertRaises(ValueError):
            SharedMemory(2,1,np.array([.5]),np.array([1.]),3)
