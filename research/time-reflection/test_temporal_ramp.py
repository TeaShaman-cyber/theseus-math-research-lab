import unittest
import numpy as np
from temporal_ramp import fraction, scatter, drude_parameters, drude_permittivity, exact_tanh_omega


class RampTests(unittest.TestCase):
    def test_equal_rise(self):
        for kind in ('tanh','erf','linear','cosine'):
            np.testing.assert_allclose(fraction(np.array([-.5,.5]),kind),[.1,.9],atol=2e-8)

    def test_abrupt(self):
        r=scatter(1.,.35,0.,'tanh')
        self.assertAlmostEqual(r['reflected_e2'],(1/.35**2*(1-.35)/2)**2)
        self.assertAlmostEqual(r['wronskian'],1.)

    def test_no_modulation(self):
        r=scatter(1.,1.,.5,'erf')
        self.assertLess(r['reflected_e2'],1e-22)

    def test_smooth_invariant(self):
        r=scatter(1.,.35,.52,'tanh')
        self.assertAlmostEqual(r['wronskian'],1.,places=10)

    def test_analytic_tanh_frequency(self):
        for rise in (.1,.5,1.):
            r=scatter(1.,.35,rise,'omega2_tanh',step=.00025)
            self.assertAlmostEqual(r['reflected_e2']/exact_tanh_omega(1.,.35,rise),1.,delta=.002)

    def test_endpoint_inversion(self):
        for epsinf in (1.8,5.3,6.):
            for n in (1+.1j,.35+.92j):
                p,g=drude_parameters(n,epsinf)
                self.assertGreater(p,0)
                self.assertGreater(g,0)
                self.assertAlmostEqual(drude_permittivity(1.,epsinf,p,g),n*n)

    def test_incompatible_drude(self):
        with self.assertRaises(ValueError):
            drude_parameters(1+.1j,.5)


class DrudeTests(unittest.TestCase):
    def test_initial_mode(self):
        from temporal_drude import mode_basis
        p,g=drude_parameters(1+.1j,5.3)
        roots,u=mode_basis(1+.1j,5.3,p,g)
        self.assertAlmostEqual(roots[0],-1j)
        np.testing.assert_allclose(u[0],np.ones(3))

    def test_no_modulation(self):
        from temporal_drude import scatter_drude
        r=scatter_drude(1+.1j,1+.1j,5.3,.52,'erf')
        self.assertLess(r['center_e2'][1],1e-20)

    def test_abrupt_mode_matching(self):
        from temporal_drude import scatter_drude
        r=scatter_drude(1+.1j,.35+.92j,5.3,0.,'erf')
        self.assertAlmostEqual(r['center_e2'][1],.004534230164,places=10)

    def test_convergence(self):
        from temporal_drude import scatter_drude
        a=scatter_drude(1+.1j,.35+.92j,5.3,6.75/13,'erf',step=.002)
        b=scatter_drude(1+.1j,.35+.92j,5.3,6.75/13,'erf',step=.001)
        self.assertAlmostEqual(a['center_e2'][1]/b['center_e2'][1],1.,delta=1e-3)

    def test_matched_material_rise(self):
        from temporal_drude import parameter_rise_factor
        from temporal_ramp import fraction
        ni,nf,eps=1+.1j,.35+.92j,5.3
        p0,g0=drude_parameters(ni,eps)
        p1,g1=drude_parameters(nf,eps)
        for kind in ('tanh','erf','linear','cosine'):
            u0,u1=parameter_rise_factor(ni,nf,eps,kind)
            f=fraction(np.array([u0,u1]),kind)
            e=drude_permittivity(1.,eps,p0+(p1-p0)*f,g0+(g1-g0)*f)
            np.testing.assert_allclose((np.sqrt(e).real-ni.real)/(nf.real-ni.real),[.1,.9],atol=1e-10)
            self.assertGreater(u1-u0,0.)
