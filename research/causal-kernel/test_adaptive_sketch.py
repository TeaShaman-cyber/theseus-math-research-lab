import unittest
import numpy as np
from kernel import direct
from recurrence import power_mixture
from adaptive_sketch import SketchMemory, sketch_attention


class SketchTests(unittest.TestCase):
    def test_loewner_residual_and_trace(self):
        rng=np.random.default_rng(42)
        d,m,r=6,2,2
        a=np.array([.3,.97])
        w=np.array([.2,.8])
        for method in ('truncate','fd'):
            mem=SketchMemory(d,m,a,w,r,method=method)
            exact=np.zeros((len(a),1+2*m,d,d),complex)
            for _ in range(25):
                k=rng.normal(size=d)+1j*rng.normal(size=d)
                v=rng.normal(size=m)
                c=np.r_[1.,np.maximum(v,0),np.maximum(-v,0)]
                exact=a[:,None,None,None]*exact+c[None,:,None,None]*np.outer(k,k.conj())
                mem.step(k,k,v)
                loss=exact-mem.factors.conj().swapaxes(-1,-2)@mem.factors
                ev=np.linalg.eigvalsh(loss)
                self.assertGreaterEqual(float(ev.min()),-1e-10)
                self.assertTrue(np.all(ev[...,-1]<=mem.rho+1e-10))
                multiplicity=r+1 if method=='fd' else 1
                np.testing.assert_allclose(np.trace(loss,axis1=-2,axis2=-1).real,
                                           multiplicity*mem.rho,atol=1e-10)
                if method=='fd':
                    # Discounted FD tail bound for every k < r+1.
                    exact_ev=np.linalg.eigvalsh(exact)
                    for top in range(r+1):
                        tail=exact_ev[...,:d-top].sum(axis=-1)
                        self.assertTrue(np.all(mem.rho<=(tail/(r+1-top))+1e-10))

    def test_output_enclosure_and_prefix(self):
        rng=np.random.default_rng(43)
        n,d,m=59,7,3
        q=rng.normal(size=(n,d))+1j*rng.normal(size=(n,d))
        k=rng.normal(size=(n,d))+1j*rng.normal(size=(n,d))
        v=rng.normal(size=(n,m))
        a,w=power_mixture(n,8.,1e-5)
        g=(a[None,:]**np.arange(n)[:,None])@w
        ref=direct(q,k,v,g)
        for method in ('truncate','fd'):
            y,lo,hi,_=sketch_attention(q,k,v,a,w,3,method=method)
            self.assertTrue(np.all(lo<=ref+1e-11))
            self.assertTrue(np.all(hi>=ref-1e-11))
            self.assertTrue(np.all(abs(y)<=np.maximum.accumulate(abs(v),axis=0)+1e-12))
            z,l,h,_=sketch_attention(q[:23],k[:23],v[:23],a,w,3,method=method)
            for x1,x2 in ((y,z),(lo,l),(hi,h)):
                np.testing.assert_array_equal(x1[:23],x2)

    def test_full_rank_matches_direct(self):
        rng=np.random.default_rng(44)
        n,d,m=17,4,2
        q=rng.normal(size=(n,d))+1j*rng.normal(size=(n,d))
        k=rng.normal(size=(n,d))+1j*rng.normal(size=(n,d))
        v=rng.normal(size=(n,m))
        a,w=np.array([.4,.95]),np.array([.3,.7])
        g=(a[None,:]**np.arange(n)[:,None])@w
        for method in ('truncate','fd'):
            y,lo,hi,_=sketch_attention(q,k,v,a,w,d,method=method)
            np.testing.assert_allclose(y,direct(q,k,v,g),atol=1e-12)
            np.testing.assert_allclose(lo,hi,atol=1e-12)

    def test_exact_direction_change_and_memory_of_loss(self):
        mem=SketchMemory(2,1,np.array([.5]),np.array([1.]),1,method='truncate')
        x=np.array([1.,0.])
        z=np.array([0.,1.])
        mem.step(x,x,np.array([1.]))
        mem.step(z,z,np.array([-1.]))
        self.assertAlmostEqual(mem.rho[0,0],.5)
        # Discarded first direction is not magically reconstructed.
        mem.step(z,np.zeros(2),np.zeros(1))
        self.assertAlmostEqual(mem.rho[0,0],.25)
        np.testing.assert_allclose(mem.factors[0,0].conj().T@mem.factors[0,0],
                                   np.diag([0.,.5]),atol=1e-12)

    def test_invalid_rank(self):
        with self.assertRaises(ValueError):
            SketchMemory(2,1,np.array([.5]),np.array([1.]),3)
