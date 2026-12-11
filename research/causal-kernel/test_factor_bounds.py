import unittest
import numpy as np
from factor_bounds import output_interval


class FactorBoundsTests(unittest.TestCase):
    def test_injected_error_enclosure(self):
        rng=np.random.default_rng(20261212)
        for scale in (1e-8,1e-4,.1):
            f=rng.normal(size=(4,7,5,5))+1j*rng.normal(size=(4,7,5,5))
            q=rng.normal(size=5)+1j*rng.normal(size=5)
            w=np.array([.1,.2,.3,.4])
            e=scale*(rng.normal(size=f.shape)+1j*rng.normal(size=f.shape))
            eta=np.linalg.norm(e,axis=(-2,-1))*1.00001
            lo,hi=output_interval(f,q,w,eta,1e-9)
            true=w@np.sum(abs((f+e)@q)**2,axis=-1)
            y=(true[1:4]-true[4:])/(true[0]+1e-9)
            self.assertTrue(np.all(lo<=y))
            self.assertTrue(np.all(y<=hi))

    def test_null_uncertainty(self):
        f=np.zeros((1,3,2,2),complex)
        f[0,:,0,:]=[1,-1]
        q=np.array([1.,1.])
        eta=np.full((1,3),1e-16)
        lo,hi=output_interval(f,q,np.array([1.]),eta,1e-32)
        self.assertLessEqual(lo[0],-1.)
        self.assertGreaterEqual(hi[0],1.)
        lo,hi=output_interval(f,q,np.array([1.]),eta,1e-9)
        self.assertLess(hi[0]-lo[0],1e-20)

    def test_invalid_budget(self):
        with self.assertRaises(ValueError):
            output_interval(np.zeros((1,3,2,2)),np.ones(2),np.ones(1),-np.ones((1,3)),1e-9)
