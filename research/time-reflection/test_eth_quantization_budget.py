"""Tests for a fixed-predictor anchor-only quantization envelope."""

import unittest
import numpy as np
from eth_variance_floor import moments, slope
from eth_quantization_budget import quantization_envelope


class QuantizationTests(unittest.TestCase):
    def test_constant_predictor(self):
        p = np.ones((1, 16, 2))
        s = moments(p, p)
        np.testing.assert_array_equal(
            quantization_envelope(s, np.ones((1, 2)), 0.1, 1.0, 0.001), 0.001
        )

    def test_observed_anchor_perturbations(self):
        rng = np.random.default_rng(42)
        p = rng.normal(0.5, 0.001, (4, 16, 5))
        y = rng.normal(0.5, 0.002, (4, 16, 5))
        q = rng.normal(0.5, 0.001, (4, 5))
        s = moments(p, y)
        d = 1 / (2 * 65199)
        for t in (1e-20, 1e-6, 1e-4):
            ref = s["my"] + slope(s["c"], s["v"], t, 1.0) * (q - s["mx"])
            b = quantization_envelope(s, q, t, 1.0, d)
            for _ in range(20):
                u = moments(p, y + d * rng.uniform(-1, 1, y.shape))
                R = u["my"] + slope(u["c"], u["v"], t, 1.0) * (q - u["mx"])
                self.assertTrue(np.all(np.abs(R - ref) <= b + 1e-14))


if __name__ == "__main__":
    unittest.main()
