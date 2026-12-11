import unittest
import numpy as np
from shared_sketch import SharedMemory
from directional_sketch import DirectionalMemory


class DirectionalTests(unittest.TestCase):
    def test_enclosure_and_tightening(self):
        rng=np.random.default_rng(42)
        d,m,r=6,2,2
        a,w=np.array([.3,.97]),np.array([.2,.8])
        u=np.linalg.qr(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))[0]
        mem=DirectionalMemory(d,m,a,w,r,u,(2,2,2))
        old=SharedMemory(d,m,a,w,r)
        exact=np.zeros((len(a),1+2*m,d,d),complex)
        for _ in range(32):
            k=rng.normal(size=d)+1j*rng.normal(size=d)
            q=rng.normal(size=d)+1j*rng.normal(size=d)
            v=rng.normal(size=m)
            c=np.r_[1.,np.maximum(v,0),np.maximum(-v,0)]
            exact=a[:,None,None,None]*exact+c[None,:,None,None]*np.outer(k,k.conj())
            _,lo,hi=mem.step(q,k,v)
            _,ol,oh=old.step(q,k,v)
            mass=w@np.einsum('i,rcij,j->rc',q.conj(),exact,q).real
            y=(mass[1:1+m]-mass[1+m:])/(mass[0]+mem.eps)
            self.assertTrue(np.all(lo<=y+1e-10))
            self.assertTrue(np.all(hi>=y-1e-10))
            self.assertTrue(np.all(lo>=ol-1e-10))
            self.assertTrue(np.all(hi<=oh+1e-10))
            np.testing.assert_array_equal(mem.state,old.state)

    def test_orthogonal_loss_not_charged(self):
        mem=DirectionalMemory(3,1,np.array([.5]),np.array([1.]),1,np.eye(3),(1,1,1))
        mem.step(np.array([1.,0.,0.]),np.array([2.,0.,0.]),np.array([1.]))
        _,lo,hi=mem.step(np.array([1.,0.,0.]),np.array([0.,1.,0.]),np.array([-1.]))
        self.assertLess(float((hi-lo).max()),1e-12)

    def test_invalid_partition(self):
        with self.assertRaises(ValueError):
            DirectionalMemory(3,1,np.array([.5]),np.array([1.]),1,np.eye(3),(1,1))
