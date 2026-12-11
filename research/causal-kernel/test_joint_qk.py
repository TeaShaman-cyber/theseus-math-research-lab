import unittest
import numpy as np
from joint_qk import maps, residual_factors, residual_budget, output_bound, grouped_budget


class JointTests(unittest.TestCase):
    def test_interaction_optimal_calibration(self):
        rng=np.random.default_rng(42)
        q=rng.normal(size=(19,6))*np.array([.01,1,2,4,8,1])
        k=rng.normal(size=(23,6))*np.array([10,1,2,1,.1,1])
        for r in (1,3,6):
            a,b=maps(q,k,r,'interaction')
            s=np.linalg.svd(q@k.T,compute_uv=False)
            loss=np.linalg.norm(q@k.T-(q@a)@(k@b).T)
            np.testing.assert_allclose(loss,np.linalg.norm(s[r:]),atol=1e-10)
            self.assertEqual(a.shape,(6,r))
            self.assertEqual(b.shape,(6,r))

    def test_rank_deficient_and_full(self):
        q=np.array([[1.,0.,0.],[2.,0.,0.],[3.,0.,0.]])
        k=np.eye(3)
        a,b=maps(q,k,2,'interaction')
        self.assertTrue(np.isfinite(a).all() and np.isfinite(b).all())
        np.testing.assert_allclose((q@a)@(k@b).T,q@k.T,atol=1e-12)

    def test_residual_bound(self):
        rng=np.random.default_rng(43)
        q,k=[rng.normal(size=(15,5)) for _ in range(2)]
        v=rng.normal(size=(15,3))
        a,b=maps(q[:8],k[:8],2,'interaction')
        c,d=residual_factors(a,b)
        np.testing.assert_allclose(c@d.T,np.eye(5)-a@b.T,atol=1e-12)
        decay=np.array([.2,.9])
        w=np.array([.4,.6])
        budget=residual_budget(q,k,c,d,decay,w)
        from kernel import direct
        g=(decay[None,:]**np.arange(len(q))[:,None])@w
        z=(q@a)@(k@b).T
        err=q@k.T-z
        ix=np.arange(len(q))
        weights=np.where(ix[:,None]>=ix[None,:],g[np.maximum(0,ix[:,None]-ix[None,:])],0)
        np.testing.assert_array_less(np.sum(weights*err**2,axis=1),budget+1e-10)
        for size in (1,2,5):
            tight=grouped_budget(q,k,c,d,decay,w,size)
            self.assertTrue(np.all(np.sum(weights*err**2,axis=1)<=tight+1e-10))
            self.assertTrue(np.all(tight<=budget+1e-10))
            np.testing.assert_array_equal(tight[:9],grouped_budget(q[:9],k[:9],c,d,decay,w,size))
        approx=direct((q@a).astype(complex),(k@b).astype(complex),v,g)
        ref=direct(q.astype(complex),k.astype(complex),v,g)
        bound=output_bound(approx,np.sum(weights*z**2,axis=1),budget,v,1e-9)
        self.assertTrue(np.all(abs(ref-approx)<=bound+1e-10))
