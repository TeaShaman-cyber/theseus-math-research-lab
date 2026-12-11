import unittest
import numpy as np
from kernel import direct
from recurrence import power_mixture, recurrent_attention


class RecurrenceTests(unittest.TestCase):
    def test_positive_mixture_all_integer_lags(self):
        n=4096
        a,w=power_mixture(n,128.,1e-5)
        self.assertTrue(np.all((a>0)&(a<1)))
        self.assertTrue(np.all(w>0))
        g=(1+np.arange(n)/128.)**-2
        gh=(a[None,:]**np.arange(n)[:,None])@w
        self.assertLessEqual(np.max(abs(gh/g-1)),1e-5)

    def test_recurrence_exact_mixture_and_bound(self):
        rng=np.random.default_rng(77)
        n,d,m=67,5,3
        q=rng.normal(size=(n,d))+1j*rng.normal(size=(n,d))
        k=rng.normal(size=(n,d))+1j*rng.normal(size=(n,d))
        v=rng.normal(size=(n,m))
        a,w=power_mixture(n,8.,1e-5)
        g=(1+np.arange(n)/8.)**-2
        gh=(a[None,:]**np.arange(n)[:,None])@w
        y,info=recurrent_attention(q,k,v,a,w)
        self.assertEqual(info['guard_rows'],0)
        np.testing.assert_allclose(y,direct(q,k,v,gh),atol=1e-12)
        err=np.max(abs(gh/g-1))
        self.assertLessEqual(np.max(abs(y-direct(q,k,v,g))),2*err/(1-err)*np.max(abs(v))+1e-12)
        z,_=recurrent_attention(q[:23],k[:23],v[:23],a,w)
        np.testing.assert_array_equal(y[:23],z)

    def test_cancellation_reported(self):
        q=np.tile([1.,1.],(13,1)).astype(complex)
        k=np.tile([1.,-1.],(13,1)).astype(complex)
        v=np.ones((13,2))
        a,w=power_mixture(13,8.,1e-5)
        y,info=recurrent_attention(q,k,v,a,w)
        self.assertEqual(info['guard_rows'],13)
        self.assertTrue(np.isnan(y).all())
