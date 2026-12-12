import unittest
import numpy as np
from identifiability import matrix, intensity_design, coherent_recover, fit_decay


class IdentifiabilityTests(unittest.TestCase):
    def test_real_matrix(self):
        a,b=.8+.2j,.15-.1j
        z=np.array([1+2j,-.2+.8j])
        v=np.stack((z.real,z.imag))
        actual=matrix(a,b)@v
        np.testing.assert_allclose(actual[0]+1j*actual[1],a*z+b*z.conj())

    def test_intensity_equivalence_and_cascade(self):
        m=matrix(.8,.2)
        n=matrix(.8j,.2j)
        np.testing.assert_allclose(m.T@m,n.T@n)
        self.assertAlmostEqual(np.linalg.norm(m@m,2),1.)
        self.assertAlmostEqual(np.linalg.norm(n@n,2),.6)
        np.testing.assert_allclose(np.linalg.svd(m,compute_uv=False),[1.,.6])

    def test_design_and_phase_recovery(self):
        phi=np.arange(3)*np.pi/3
        self.assertEqual(np.linalg.matrix_rank(intensity_design(phi)),3)
        z=np.array([1,1j])
        a,b=.8+.2j,.15-.1j
        aa,bb=coherent_recover(z,a*z+b*z.conj())
        np.testing.assert_allclose([aa,bb],[a,b])
        with self.assertRaises(ValueError):
            coherent_recover(np.array([1,2]),np.array([1,2]))

    def test_decay_exact(self):
        x=np.array([8.,10.,12.,16.,22.,37.])
        y=4*np.exp(-2*(x/8-1))-.1
        r=fit_decay(x,y,'exponential')
        self.assertLess(r['sse'],1e-4)
        self.assertAlmostEqual(r['rate'],2.,delta=.02)
