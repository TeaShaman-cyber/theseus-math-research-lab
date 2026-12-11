import unittest
import numpy as np
from kernel import direct, fft_attention, features


class KernelTests(unittest.TestCase):
    def test_features(self):
        rng = np.random.default_rng(42)
        q = rng.normal(size=(11,4))+1j*rng.normal(size=(11,4))
        k = rng.normal(size=(13,4))+1j*rng.normal(size=(13,4))
        self.assertEqual(features(q).shape, (11,16))
        np.testing.assert_allclose(features(q)@features(k).T, np.abs(q@k.conj().T)**2, atol=1e-12)

    def test_fft_prefix_and_channels(self):
        rng = np.random.default_rng(43)
        for n,d,m in ((1,1,1),(23,4,3),(37,5,7)):
            q = rng.normal(size=(n,d))+1j*rng.normal(size=(n,d))
            k = rng.normal(size=(n,d))+1j*rng.normal(size=(n,d))
            v = rng.normal(size=(n,m))
            g = 1/(1+np.arange(n)/8)**2
            ref = direct(q,k,v,g,eps=1e-9)
            for block in (1,7,64):
                y,_ = fft_attention(q,k,v,g,eps=1e-9,block=block)
                np.testing.assert_allclose(y,ref,atol=1e-11)
            cut = max(1,n//2)
            short,_ = fft_attention(q[:cut],k[:cut],v[:cut],g[:cut],eps=1e-9)
            np.testing.assert_allclose(y[:cut],short,atol=1e-11)

    def test_zero_and_nearly_orthogonal(self):
        q = np.tile([1.,0.],(13,1)).astype(complex)
        k = np.tile([0.,1.],(13,1)).astype(complex)
        k[-1,0] = 1e-10
        v = np.ones((13,2))
        g = np.ones(13)
        y,info = fft_attention(q,k,v,g,eps=1e-24)
        np.testing.assert_allclose(y,direct(q,k,v,g,eps=1e-24),atol=1e-9)
        self.assertGreater(info['fallback_rows'],0)

    def test_invalid(self):
        x = np.ones((3,2),complex)
        with self.assertRaises(ValueError):
            fft_attention(x,x,x.real,np.array([1.,-1.,1.]))

    def test_feature_dimension_and_cancellation(self):
        d=4
        e=np.eye(d,dtype=complex)
        states=list(e)
        for i,j in zip(*np.triu_indices(d,1)):
            states.extend((e[i]+e[j],e[i]+1j*e[j]))
        a=features(np.array(states))
        self.assertEqual(np.linalg.matrix_rank(a),d*d)
        q=np.tile([1.,1.],(23,1)).astype(complex)
        k=np.tile([1.,-1.],(23,1)).astype(complex)
        k[-1,1]+=1e-7
        v=np.ones((23,2))
        g=1/(1+np.arange(23)/8)**2
        y,info=fft_attention(q,k,v,g,eps=1e-18)
        np.testing.assert_allclose(y,direct(q,k,v,g,eps=1e-18),atol=1e-10)
        self.assertEqual(info['fallback_rows'],23)
