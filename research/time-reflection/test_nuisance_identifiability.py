"""Tests of selective nuisance invariance and calibration observability."""

import unittest
import numpy as np
from nuisance_identifiability import (
    quadratic_difference,
    projected_difference,
    sensitivity,
    calibration_map,
)


class NuisanceTests(unittest.TestCase):
    def setUp(self):
        self.H = np.array([[2.0, 1.0, 1.0], [1.0, 3.0, -1.0], [1.0, -1.0, 2.0]])
        self.U = np.eye(3)[:, :2]
        self.P = np.eye(3) - self.U @ self.U.T
        self.m = np.array([3.0, 2.0, 4.0])
        self.d = np.array([0.0, 0.0, 1.0])
        self.A = np.array([[0.0, 0.0, 0.5], [0.0, 0.0, -0.5]])

    def test_selective_invariance_retains_stable_state(self):
        a = projected_difference(self.H, self.m, self.d, self.A, self.P)
        b = projected_difference(
            self.H, self.m + self.U @ np.array([2.0, -1.0]), self.d, self.A, self.P
        )
        self.assertAlmostEqual(a, b)
        self.assertAlmostEqual(a, 17.5)
        self.assertAlmostEqual(
            quadratic_difference(self.H, self.P @ self.m, self.d, self.A), a
        )

    def test_indistinguishable_worlds(self):
        v = self.U @ np.array([1.0, -1.0])
        # Opposite shifts in physical state and instrumental offset.
        m0 = self.m + v
        m1 = self.m - v
        np.testing.assert_array_equal(m0 - v, m1 + v)
        self.assertAlmostEqual(
            quadratic_difference(self.H, m0, self.d, self.A)
            - quadratic_difference(self.H, m1, self.d, self.A),
            8.0,
        )

    def test_exact_ball_radius(self):
        t = sensitivity(self.H, self.d, self.U, np.eye(3))
        e = t / np.linalg.norm(t)
        y = quadratic_difference(self.H, self.m, self.d, self.A)
        Y = quadratic_difference(self.H, self.m + self.U @ e, self.d, self.A)
        self.assertAlmostEqual(Y - y, np.linalg.norm(t))

    def test_targeted_calibration(self):
        T = np.array([[2.0, -2.0]])
        K = calibration_map(T, np.array([[1.0, -1.0]]))
        np.testing.assert_allclose(K, [[2.0]])
        self.assertIsNone(calibration_map(T, np.array([[1.0, 1.0]])))
        T = np.array([[2.0, -2.0], [4.0, 2.0]])
        self.assertIsNone(calibration_map(T, np.array([[1.0, -1.0]])))
        np.testing.assert_allclose(calibration_map(T, np.eye(2)), T)

    def test_misaligned_projector_radius(self):
        u = np.array([[1.0], [0.0]])
        v = np.array([[0.6], [0.8]])
        P = np.eye(2) - v @ v.T
        t = sensitivity(np.eye(2), np.array([0.0, 1.0]), u, P)
        self.assertAlmostEqual(abs(t[0]), 0.96)


if __name__ == "__main__":
    unittest.main()
