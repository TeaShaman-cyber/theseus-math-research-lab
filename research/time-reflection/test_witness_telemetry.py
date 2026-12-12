import unittest
from witness_telemetry import Moments, constrained_gain, minimax_gain, worst_variable_leak_ratio


class WitnessTests(unittest.TestCase):
    def test_gain_cap(self):
        s = Moments(2, 8, 2, 4)
        self.assertEqual(constrained_gain(s, .1, .05), .5)
        self.assertEqual(constrained_gain(s, 0, .05), 2)

    def test_wrong_sign(self):
        s = Moments(2, 2, 2, -2)
        self.assertEqual(constrained_gain(s, .1, .05), 0)
        self.assertGreater(s.ratio(.5), 1)

    def test_nonworsening_interval(self):
        s = Moments(2, 8, 2, 4)
        self.assertEqual(s.safe_upper(), 4)
        self.assertAlmostEqual(s.ratio(4), 1)
        self.assertLess(s.ratio(2), 1)

    def test_minimax_stationary_candidate(self):
        a = Moments(1, 1, 1, .5)
        b = Moments(1, 1, 4, .75)
        # q_a=1-g+g^2 and q_b=1-1.5g+4g^2.
        self.assertAlmostEqual(minimax_gain([a,b], 1), .1875)

    def test_minimax_interior_intersection(self):
        a = Moments(1, 1, 1, .8)
        b = Moments(1, 1, .4, .5)
        self.assertAlmostEqual(minimax_gain([a,b], 1.5), 1.)

    def test_leakage_adversarial_sign(self):
        s = Moments(2, 2, 2, 0)
        self.assertAlmostEqual(worst_variable_leak_ratio(s, 0, 1, .1, 1.), 1)
        self.assertAlmostEqual(worst_variable_leak_ratio(s, .5, .5, .1, 1.),
                               (1.25+.05+.000625)**.5)

    def test_invalid_leak_bound(self):
        with self.assertRaises(ValueError):
            constrained_gain(Moments(2, 2, 2, 0), -.1, .05)


if __name__ == '__main__':
    unittest.main()
