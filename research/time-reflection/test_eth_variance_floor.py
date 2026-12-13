"""Deterministic checks for the local perturbation envelope."""

import unittest
import numpy as np
from eth_variance_floor import moments, slope, envelope


class FloorTests(unittest.TestCase):
    def test_guard_matches_old_above_floor(self):
        c = np.array([0.2, -0.1, 2.0])
        v = np.array([0.3, 0.4, 0.5])
        np.testing.assert_allclose(
            slope(c, v, 0.1, 1), np.clip((c + v) / (2 * v), 0, 2)
        )

    def test_zero_and_threshold(self):
        np.testing.assert_allclose(
            slope(np.zeros(3), np.array([0.0, 0.5, 1.0]), 1.0, 1), [1.0, 0.75, 0.5]
        )

    def test_bounded_perturbation(self):
        rng = np.random.default_rng(42)
        p = rng.normal(0.5, 0.001, (4, 16, 5))
        y = rng.normal(0.5, 0.002, (4, 16, 5))
        q = rng.normal(0.5, 0.001, (4, 5))
        s = moments(p, y)
        d = np.full_like(q, 0.00003)
        for t in (1e-20, 1e-6, 1e-4):
            a = slope(s["c"], s["v"], t, 1.0)
            ref = s["my"] + a * (q - s["mx"])
            b = envelope(s, q, t, 1.0, d)
            for _ in range(20):
                P = p + d[:, None] * rng.uniform(-1, 1, p.shape)
                Y = y + d[:, None] * rng.uniform(-1, 1, y.shape)
                Q = q + d * rng.uniform(-1, 1, q.shape)
                u = moments(P, Y)
                A = slope(u["c"], u["v"], t, 1.0)
                R = u["my"] + A * (Q - u["mx"])
                self.assertTrue(np.all(np.abs(R - ref) <= b + 1e-14))

    def test_zero_envelope(self):
        p = np.arange(16, dtype=float)[None, :, None]
        s = moments(p, p + 1)
        np.testing.assert_array_equal(
            envelope(s, np.array([[7.0]]), 0.1, 1.0, 0.0), 0.0
        )


if __name__ == "__main__":
    unittest.main()
