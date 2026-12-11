import unittest
import numpy as np
from kernel import direct
from recurrence import power_mixture
from projection import projected_attention


class ProjectionTests(unittest.TestCase):
    def test_exact_subspace_and_prefix(self):
        rng=np.random.default_rng(42)
        n,d,r,m=51,8,2,3
        u=np.linalg.qr(rng.normal(size=(d,r))+1j*rng.normal(size=(d,r)))[0]
        q=(rng.normal(size=(n,r))+1j*rng.normal(size=(n,r)))@u.T
        k=(rng.normal(size=(n,r))+1j*rng.normal(size=(n,r)))@u.T
        v=rng.normal(size=(n,m))
        a,w=power_mixture(n,8.,1e-5)
        g=(a[None,:]**np.arange(n)[:,None])@w
        y,b,info=projected_attention(q,k,v,a,w,u)
        self.assertEqual(info['guard_rows'],0)
        np.testing.assert_allclose(y,direct(q,k,v,g),atol=1e-12)
        self.assertLess(float(b.max()),1e-12)
        z,c,_=projected_attention(q[:23],k[:23],v[:23],a,w,u)
        np.testing.assert_array_equal(y[:23],z)
        np.testing.assert_array_equal(b[:23],c)

    def test_error_bound(self):
        rng=np.random.default_rng(123)
        n,d,m=67,8,3
        q=rng.normal(size=(n,d))+1j*rng.normal(size=(n,d))
        k=rng.normal(size=(n,d))+1j*rng.normal(size=(n,d))
        v=rng.normal(size=(n,m))
        a,w=power_mixture(n,8.,1e-5)
        g=(a[None,:]**np.arange(n)[:,None])@w
        ref=direct(q,k,v,g)
        for r in (1,3,7,8):
            u=np.linalg.qr(rng.normal(size=(d,r))+1j*rng.normal(size=(d,r)))[0]
            y,b,info=projected_attention(q,k,v,a,w,u)
            self.assertEqual(info['guard_rows'],0)
            self.assertTrue(np.all(abs(y-ref)<=b+1e-12))

    def test_missing_direction_is_not_false_confidence(self):
        q=k=np.tile([0.,1.],(13,1)).astype(complex)
        v=np.ones((13,1))
        a,w=power_mixture(13,8.,1e-5)
        g=(a[None,:]**np.arange(13)[:,None])@w
        y,b,info=projected_attention(q,k,v,a,w,np.array([[1.],[0.]]))
        self.assertEqual(info['guard_rows'],0)
        np.testing.assert_array_equal(y,0.)
        self.assertTrue(np.all(abs(direct(q,k,v,g)-y)<=b))
        self.assertGreaterEqual(b.min(),.99)

    def test_nonorthogonal_basis_rejected(self):
        q=k=np.ones((2,2),complex)
        with self.assertRaises(ValueError):
            projected_attention(q,k,np.ones((2,1)),np.array([.5]),np.array([1.]),np.ones((2,1)))
