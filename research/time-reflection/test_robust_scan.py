import unittest
import numpy as np
from scan_covariance import contrast, trapezoid, variance
from robust_scan import pulse, penalized_weights, select_weights, support_weights, tail_bound


class RobustScanTests(unittest.TestCase):
    def setUp(self):
        self.t=np.linspace(-1000/3,1000/3,21)
        self.w=trapezoid(self.t)
        self.s=pulse(self.t,150,0,'gaussian')
        self.p=np.array([pulse(self.t,f,x,'gaussian')
                         for f in (120,150,180) for x in (-20,0,20)])
        self.cov=.3**np.abs(np.subtract.outer(np.arange(21),np.arange(21)))

    def test_constraints_and_penalty(self):
        c=penalized_weights(self.s,self.t,self.cov,self.p,1000.)
        np.testing.assert_allclose([c@self.s,c.sum(),c@self.t], [1,0,0],atol=1e-10)
        d=penalized_weights(self.s,self.t,self.cov,self.p,0.)
        self.assertLess(np.linalg.norm(self.p@c-1),np.linalg.norm(self.p@d-1))

    def test_selection_and_convex_hull(self):
        c,lam=select_weights(self.s,self.t,self.cov,self.p,.03)
        self.assertGreater(lam,0)
        self.assertLessEqual(np.max(abs(self.p@c-1)),.03+1e-12)
        rng=np.random.default_rng(42)
        mixed=rng.dirichlet(np.ones(len(self.p)),size=100)@self.p
        self.assertLessEqual(np.max(abs(mixed@c-1)),.03+1e-12)

    def test_zero_penalty_matches_nominal(self):
        from scan_covariance import template_weights
        np.testing.assert_allclose(penalized_weights(self.s,self.t,self.cov,self.p,0.),
                                   template_weights(self.s,self.t,self.cov))

    def test_support_constraints_and_tail(self):
        inside=np.abs(self.t)<=170
        c=support_weights(self.w,self.t,self.cov,inside)
        np.testing.assert_allclose(c[inside],self.w[inside])
        np.testing.assert_allclose([c.sum(),c@self.t],[0,0],atol=1e-10)
        for s in self.p:
            mass=self.w[~inside]@s[~inside]
            self.assertLessEqual(abs(c@s-1),tail_bound(c,self.w,inside,mass)+1e-12)
        # All supported impulses have exact integrated amplitude.
        np.testing.assert_allclose(c[inside]/self.w[inside],1)

    def test_minimum_variance_support(self):
        inside=np.abs(self.t)<=170
        c=support_weights(self.w,self.t,self.cov,inside)
        d=contrast(self.w,10)
        np.testing.assert_allclose(d[inside],self.w[inside])
        self.assertLessEqual(variance(c,self.cov),variance(d,self.cov)+1e-9)

    def test_unrestricted_support_impossible(self):
        with self.assertRaises(ValueError):
            support_weights(self.w,self.t,self.cov,np.ones(21,bool))

    def test_long_tails(self):
        for kind in ('gaussian','sech2','lorentz'):
            self.assertAlmostEqual(self.w@pulse(self.t,150,0,kind),1)
        self.assertGreater(self.w[abs(self.t)>170]@pulse(self.t,150,0,'lorentz')[abs(self.t)>170],
                           self.w[abs(self.t)>170]@self.s[abs(self.t)>170])


class LowerBoundTests(unittest.TestCase):
    def test_exact_ar1_quadratic(self):
        from fractions import Fraction as F
        from robust_scan import ar1_inverse_quadratic
        self.assertEqual(ar1_inverse_quadratic([F(1),F(2)],F(1,2)),F(4))

    def test_witness_bound_below_feasible_variance(self):
        from robust_scan import signed_witness, witness_sd_lower
        t=np.linspace(-1000/3,1000/3,21)
        s=pulse(t,150,0,'gaussian')
        p=np.array([pulse(t,f,x,'gaussian') for f in (120,150,180) for x in (-20,0,20)])
        cov=.3**np.abs(np.subtract.outer(np.arange(21),np.arange(21)))
        c,_=select_weights(s,t,cov,p,.03)
        mu,a=signed_witness(s,t,cov,p,1000.)
        lower=witness_sd_lower(s,t,cov,p,mu,a,.03)
        self.assertGreater(lower,0.)
        self.assertLessEqual(lower,np.sqrt(variance(c,cov))+1e-10)

    def test_exact_witness_tiny_model(self):
        from fractions import Fraction as F
        from robust_scan import exact_ar1_ratio_squared
        s=[0,1,0]
        t=[-1,0,1]
        p=[s]
        c=[-.5,1,-.5]
        # z=s-1/3, with c^T z=1. Exact Cauchy equality.
        # 1/3 approximated by a rational argument, not float.
        val=exact_ar1_ratio_squared(s,t,p,[1,F(-1,3),0],[0],F(0),F(0),c)
        self.assertEqual(val,F(1))
