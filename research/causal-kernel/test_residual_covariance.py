import unittest
import numpy as np
from residual_covariance import CovarianceBudget, covariance_budget, centered_variance_bound, range_variance
from joint_qk import maps, residual_factors


class ResidualCovarianceTests(unittest.TestCase):
    def test_spectral_invariant(self):
        rng=np.random.default_rng(42)
        a,w=np.array([.3,.97]),np.array([.2,.8])
        for r in (1,3,6):
            mem=CovarianceBudget(6,a,w,r)
            exact=np.zeros((2,6,6))
            for _ in range(25):
                k,q=rng.normal(size=(2,6))
                exact=a[:,None,None]*exact+np.outer(k,k)
                lo,hi=mem.step(q,k)
                diff=exact-mem.factors.swapaxes(-1,-2)@mem.factors
                ev=np.linalg.eigvalsh(diff)
                self.assertTrue(np.all(ev[...,0]>=-1e-10))
                self.assertTrue(np.all(ev[...,-1]<=mem.rho+1e-10))
                true=w@np.einsum('i,rij,j->r',q,exact,q)
                self.assertLessEqual(lo,true+1e-10)
                self.assertGreaterEqual(hi,true-1e-10)
                if r==6:
                    self.assertAlmostEqual(lo,true,places=10)
                    self.assertAlmostEqual(hi,true,places=10)

    def test_prefix_and_exact_residual(self):
        rng=np.random.default_rng(43)
        q,k=rng.normal(size=(2,17,5))
        a,w=np.array([.3,.9]),np.array([.4,.6])
        u,z=maps(q[:8],k[:8],2,'interaction')
        c,d=residual_factors(u,z)
        x,y=q@c,k@d
        lo,hi,_=covariance_budget(x,y,a,w,5)
        lag=np.arange(len(q))
        g=(a[None,:]**lag[:,None])@w
        env=np.where(lag[:,None]>=lag[None,:],g[np.maximum(0,lag[:,None]-lag[None,:])],0)
        exact=np.sum(env*((q@k.T)-(q@u)@(k@z).T)**2,axis=1)
        np.testing.assert_allclose(lo,exact,atol=1e-10)
        np.testing.assert_allclose(hi,exact,atol=1e-10)
        p0,p1,_=covariance_budget(x[:8],y[:8],a,w,5)
        np.testing.assert_array_equal(p0,lo[:8])
        np.testing.assert_array_equal(p1,hi[:8])

    def test_centered_variance_enclosure(self):
        rng=np.random.default_rng(44)
        n,m=23,3
        a,e=rng.normal(size=(2,n,n))
        g=np.tri(n)*rng.uniform(.1,1.,size=(n,n))
        v=rng.normal(size=(n,m))
        eps=1e-9
        dp=np.sum(g*a*a,axis=1)
        b=np.sum(g*e*e,axis=1)
        y=(g*a*a)@v/(dp+eps)[:,None]
        exact=(g*(a+e)**2)@v/(np.sum(g*(a+e)**2,axis=1)+eps)[:,None]
        var=np.einsum('ts,tsm->tm',g*a*a,(v[None,:,:]-y[:,None,:])**2)
        cap=np.maximum.accumulate(abs(v),axis=0)+abs(y)
        coarse=range_variance(y,dp,v,eps)
        self.assertTrue(np.all(var<=coarse+1e-10))
        bound=centered_variance_bound(dp,b,var,cap,eps)
        self.assertTrue(np.all(abs(exact-y)<=centered_variance_bound(dp,b,coarse,cap,eps)+1e-10))
        self.assertTrue(np.all(abs(exact-y)<=bound+1e-10))
