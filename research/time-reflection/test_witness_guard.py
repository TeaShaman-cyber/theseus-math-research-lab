import unittest
from fractions import Fraction as F
from witness_telemetry import Moments
from witness_guard import rectangle_gain, ratio_gain, ratio_lower, evaluate


class WitnessGuardTests(unittest.TestCase):
    def test_scale_invariant_ratio_not_rectangle(self):
        regimes=[Moments(1,1,1,1),Moments(1,100,100,100)]
        self.assertAlmostEqual(rectangle_gain(regimes,.5),.01)
        self.assertEqual(ratio_gain(regimes,.5),.5)

    def test_mixture_certificate_exact(self):
        # Calibration regimes can change in scale and relative frequency.
        r=F(1,4)
        g=F(1,4)
        for a,b in [(F(1),F(0)),(F(0),F(1)),(F(2,7),F(13,7))]:
            xx=a*2+b*8
            xy=a*1+b*2
            self.assertGreaterEqual(xy,r*xx)
            self.assertLessEqual(g*g*xx-2*g*xy,0)

    def test_no_positive_lower_bound_abstains(self):
        self.assertEqual(ratio_gain([Moments(1,1,1,-.5)],.5),0)

    def test_zero_reference_has_no_information(self):
        self.assertEqual(ratio_gain([Moments(1,1,0,0)],.5),0)

    def test_new_regime_is_not_certified(self):
        cal=[Moments(2,2,2,2),Moments(2,2,2,2)]
        self.assertEqual(ratio_lower(cal),1)
        result=evaluate([{'cal':cal,'test':Moments(4,4,4,-4)}],.5)
        self.assertEqual(result['ratio_guard']['worse'],1)
        self.assertEqual(result['ratio_premise'],0)

    def test_mixed_regimes_replay(self):
        cal=[Moments(2,2,2,1),Moments(2,4,4,1)]
        out=evaluate([{'cal':cal,'test':Moments(4,6,6,2)}],.5)
        self.assertEqual(out['ratio_premise'],1)
        self.assertEqual(out['ratio_guard']['worse'],0)
        self.assertAlmostEqual(out['ratio_guard']['meanGain'],.25)


if __name__=='__main__':
    unittest.main()
