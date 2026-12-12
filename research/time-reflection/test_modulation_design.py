import unittest
from fractions import Fraction as F
import numpy as np
from modulation_design import balanced_patterns, moments, autocorrelation, ar_variance, residual_memory, select_design


class ModulationTests(unittest.TestCase):
    def test_exact_four_shot_controls(self):
        for s,v in [('AABB',F(63,125)),('ABAB',F(23,125)),('ABBA',F(27,125))]:
            self.assertEqual(ar_variance(s,F(4,5)),v)

    def test_balance_and_moments(self):
        self.assertEqual(len(balanced_patterns(4)),6)
        self.assertEqual(moments('ABBA',2),(0,0,4))
        self.assertEqual(moments('ABBABAABBAABABBA',3),(0,0,0,0))

    def test_memory_direct(self):
        s='ABABBABBAAAABBBA'
        r=F(1,2)
        a=np.array([1 if x=='A' else -1 for x in s])
        u=(a+1)/2
        y=np.zeros(len(a))
        for lag in range(1,128):
            y+=float(r)**(lag-1)*np.roll(u,lag)
        self.assertAlmostEqual(float(residual_memory(s,r)),2/len(a)*a@y)
        self.assertEqual(autocorrelation(s,1),0)

    def test_exhaustive_choice(self):
        s,count=select_design(16,F(4,5))
        self.assertEqual(count,4)
        self.assertEqual(moments(s,2),(0,0,0))
        self.assertEqual(sum((1 if x=='A' else -1)*(-1)**i for i,x in enumerate(s)),0)
        self.assertEqual(autocorrelation(s,1),0)
        self.assertAlmostEqual(float(ar_variance(s,F(4,5))),.10115369714073594)

    def test_white_noise_invariance(self):
        for s in balanced_patterns(4):
            self.assertEqual(ar_variance(s,F(0)),1)
