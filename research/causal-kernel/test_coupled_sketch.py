import unittest
import numpy as np
from coupled_sketch import CoupledMemory, signed_loss_budget
from directional_sketch import DirectionalMemory


class CoupledTests(unittest.TestCase):
    def test_signed_block_spectrum(self):
        rng=np.random.default_rng(42)
        for c in (-10.,-1.,0.,1.,10.):
            b=rng.normal(size=3)+1j*rng.normal(size=3)
            cov=np.zeros((4,4),complex)
            cov[:-1,-1]=b
            cov[-1,:-1]=b.conj()
            cov[-1,-1]=c
            l,u=signed_loss_budget(cov)
            np.testing.assert_allclose([-l,u],np.linalg.eigvalsh(cov)[[0,-1]],atol=1e-12)

    def test_constant_channel_cancellation(self):
        a,w=np.array([.5]),np.array([1.])
        mem=CoupledMemory(2,1,a,w,1,np.eye(2),(1,1),(-1.,0.,1.))
        for k in (np.array([1.,1.]),np.array([1.,-1.])):
            _,lo,hi=mem.step(np.array([1.,0.]),k,np.ones(1))
        self.assertLess(float((hi-lo).max()),1e-7)
        true=1.5/(1.5+mem.eps)
        self.assertTrue(lo[0]<=true+1e-12 and true<=hi[0]+1e-12)

    def test_dense_reference_and_intersection(self):
        rng=np.random.default_rng(44)
        d,m,r=6,2,2
        a,w=np.array([.3,.97]),np.array([.2,.8])
        frame=np.linalg.qr(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))[0]
        mem=CoupledMemory(d,m,a,w,r,frame,(2,4),(-1.,0.,1.))
        baseline=DirectionalMemory(d,m,a,w,r,frame,(2,4))
        exact=np.zeros((len(a),1+2*m,d,d),complex)
        for _ in range(40):
            q=rng.normal(size=d)+1j*rng.normal(size=d)
            k=rng.normal(size=d)+1j*rng.normal(size=d)
            v=3*rng.normal(size=m)
            c=np.r_[1.,np.maximum(v,0),np.maximum(-v,0)]
            exact=a[:,None,None,None]*exact+c[None,:,None,None]*np.outer(k,k.conj())
            _,lo,hi=mem.step(q,k,v)
            _,ol,oh=baseline.step(q,k,v)
            mass=w@np.einsum('i,rcij,j->rc',q.conj(),exact,q).real
            y=(mass[1:1+m]-mass[1+m:])/(mass[0]+mem.eps)
            self.assertTrue(np.all(lo<=y+1e-10))
            self.assertTrue(np.all(hi>=y-1e-10))
            self.assertTrue(np.all(lo>=ol-1e-10))
            self.assertTrue(np.all(hi<=oh+1e-10))
            np.testing.assert_array_equal(mem.state,baseline.state)
            actual=mem.basis@mem.state@mem.basis.conj().T
            e=exact-actual
            centered=e[:,1:1+m,None]-e[:,1+m:,None]-mem.anchors[None,None,:,None,None]*e[:,0,None,None]
            ev=np.linalg.eigvalsh(centered)
            self.assertTrue(np.all(ev[...,0]>=-mem.anchor_lower-1e-10))
            self.assertTrue(np.all(ev[...,-1]<=mem.anchor_upper+1e-10))

    def test_invalid_anchors(self):
        with self.assertRaises(ValueError):
            CoupledMemory(2,1,np.array([.5]),np.array([1.]),1,np.eye(2),(1,1),(0.,0.))
