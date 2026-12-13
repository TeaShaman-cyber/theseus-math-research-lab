"""Small checks for witness-domain perturbation propagation."""

import unittest
import numpy as np
from eth_witness_budget import product_bound, reference_envelope, reference
from eth_variance_floor import moments


class WitnessTests(unittest.TestCase):
    def test_quadratic_product_bound(self):
        z = np.array([[2.0, -3.0]])
        h = np.array([[0.1, 0.2]])
        from eth_quadratic import residual_features

        for sign in (-1, 1):
            Z = z + sign * h
            self.assertTrue(
                np.all(
                    np.abs(residual_features(Z, 2) - residual_features(z, 2))
                    <= product_bound(z, h) + 1e-14
                )
            )

    def test_common_offset_cancels(self):
        p = np.arange(16, dtype=float)[None, :, None] / 100
        y = p * 0.8 + 1
        q = np.array([[0.3]])
        for floor in (0.0001, 0.1):
            r = reference(moments(p, y), q, floor, 1.0)
            R = reference(moments(p + 0.2, y), q + 0.2, floor, 1.0)
            np.testing.assert_allclose(r, R, rtol=0, atol=1e-14)

    def test_anchor_query_box(self):
        rng = np.random.default_rng(42)
        p = rng.normal(0.5, 0.001, (4, 16, 5))
        y = rng.normal(0.5, 0.002, (4, 16, 5))
        q = rng.normal(0.5, 0.001, (4, 5))
        s = moments(p, y)
        d = 0.00003
        h = 0.00001
        for floor in (1e-20, 1e-6, 1e-4):
            r = reference(s, q, floor, 1.0)
            b = reference_envelope(s, q, floor, 1.0, d, h)
            for _ in range(20):
                P = p + d * rng.uniform(-1, 1, p.shape)
                Q = q + h * rng.uniform(-1, 1, q.shape)
                R = reference(moments(P, y), Q, floor, 1.0)
                self.assertTrue(np.all(np.abs(R - r) <= b + 1e-14))


if __name__ == "__main__":
    unittest.main()
