"""Small deterministic tests of the quadratic residual feature map."""

import unittest
import numpy as np
from eth_quadratic import residual_features


class QuadraticTests(unittest.TestCase):
    def test_feature_dimension(self):
        z = np.arange(20, dtype=float).reshape(5, 4)
        q = residual_features(z, 3)
        self.assertEqual(q.shape, (5, 6))

    def test_even_under_sign_reversal(self):
        z = np.arange(20, dtype=float).reshape(5, 4) - 10
        np.testing.assert_array_equal(residual_features(z, 3), residual_features(-z, 3))

    def test_cross_terms_are_present(self):
        z = np.array([[2.0, 3.0]])
        np.testing.assert_array_equal(residual_features(z, 2), [[4.0, 6.0, 9.0]])

    def test_unused_coordinates_do_not_change_features(self):
        z = np.arange(20, dtype=float).reshape(5, 4)
        q = residual_features(z, 2)
        z[:, 2:] += 100
        np.testing.assert_array_equal(q, residual_features(z, 2))


if __name__ == "__main__":
    unittest.main()
