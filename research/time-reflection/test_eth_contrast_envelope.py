"""Tests for empirical contrast envelopes."""

import unittest
import numpy as np
from eth_contrast_envelope import basis, gram, patterns, upper_factor


class EnvelopeTests(unittest.TestCase):
    def test_affine_nullspace(self):
        Q = basis(10)
        np.testing.assert_allclose(Q.T @ np.ones(10), 0, atol=1e-12)
        np.testing.assert_allclose(Q.T @ np.arange(10), 0, atol=1e-12)
        np.testing.assert_allclose(Q.T @ Q, np.eye(8), atol=1e-12)

    def test_uncentered_moment_preserves_bias(self):
        x = np.tile([2.0, -3.0], (5, 1))
        np.testing.assert_allclose(gram(x), [[4.0, -6.0], [-6.0, 9.0]])

    def test_generalized_upper_bound(self):
        C = np.array([[4.0, 1.0], [1.0, 2.0]])
        self.assertAlmostEqual(upper_factor(C, 3 * C), 3.0)
        self.assertAlmostEqual(upper_factor(np.eye(2), np.diag([1.0, 5.0])), 5.0)

    def test_schedule_family(self):
        p, W = patterns(12)
        self.assertEqual(len(p), 136)
        np.testing.assert_allclose(W.sum(1), 0, atol=1e-12)
        np.testing.assert_allclose(W @ np.arange(12), 0, atol=1e-12)
        np.testing.assert_allclose(np.maximum(W, 0).sum(1), 1.0)


if __name__ == "__main__":
    unittest.main()
