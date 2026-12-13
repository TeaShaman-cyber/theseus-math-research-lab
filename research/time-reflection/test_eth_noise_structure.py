"""Finite-difference diagnostics, with no cross-window pairs."""

import unittest
import numpy as np
from eth_noise_structure import second_moment, fit_rw_white, predict_second


class NoiseTests(unittest.TestCase):
    def test_affine_removed_within_each_window(self):
        x = np.array([2 + 3 * np.arange(10), 100 - 7 * np.arange(10)], dtype=float)
        self.assertEqual(second_moment(x, 2), 0.0)

    def test_quadratic_exact(self):
        x = np.arange(12, dtype=float)[None, :] ** 2
        self.assertEqual(second_moment(x, 3), 324.0)

    def test_recover_population_moments(self):
        q, B = fit_rw_white(22.0, 26.0)
        self.assertEqual((q, B), (2.0, 3.0))
        self.assertEqual(predict_second(q, B, 4), 34.0)

    def test_negative_not_clipped(self):
        self.assertEqual(fit_rw_white(12.0, 10.0)[0], -1.0)
        self.assertLess(fit_rw_white(1.0, 3.0)[1], 0)

    def test_no_cross_boundary(self):
        x = np.array([[0, 0, 0], [100, 100, 100]], dtype=float)
        self.assertEqual(second_moment(x, 1), 0.0)


if __name__ == "__main__":
    unittest.main()
