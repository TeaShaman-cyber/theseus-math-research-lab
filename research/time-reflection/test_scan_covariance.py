import unittest
import numpy as np
from scan_covariance import trapezoid, contrast, variance, template_weights, figure_s14


class ScanCovarianceTests(unittest.TestCase):
    def test_exact_contrast_and_covariance(self):
        x=np.linspace(0,1,11)
        w=trapezoid(x)
        c=contrast(w,10)
        y=np.arange(11.)**2
        self.assertAlmostEqual(c@y,w@(y-(y[:5].sum()+y[-5:].sum())/10))
        self.assertAlmostEqual(c.sum(),0)
        self.assertAlmostEqual(variance(c,np.eye(11)),.015)

    def test_nonuniform_grid(self):
        np.testing.assert_allclose(trapezoid([0,1,3]),[.5,1.5,1])

    def test_common_mode_cancels(self):
        c=contrast(trapezoid(np.linspace(0,1,21)),10)
        np.testing.assert_allclose(variance(c,np.eye(21)+4*np.ones((21,21))),variance(c,np.eye(21)))

    def test_template_estimator(self):
        t=np.linspace(-3,3,21)
        w=trapezoid(t)
        s=np.exp(-t*t)
        s/=w@s
        cov=np.eye(21)
        c=template_weights(s,t,cov)
        np.testing.assert_allclose([c@s,c.sum(),c@t],[1,0,0],atol=1e-12)
        self.assertLess(variance(c,cov),variance(contrast(w,6),cov)/(contrast(w,6)@s)**2)

    def test_rank_deficiency(self):
        with self.assertRaises(ValueError):
            template_weights(np.ones(5),np.arange(5),np.eye(5))

    def test_figure_readback(self):
        f=figure_s14()
        self.assertAlmostEqual(f['A']['integral_fs'],3.4e-6,delta=.1e-6)
        self.assertGreater(f['A']['edge_mean'],3e-9)
        self.assertLess(abs(f['B']['integral_fs']),.1e-6)
