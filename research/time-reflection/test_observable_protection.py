import unittest

import numpy as np
from observable_protection import basis, input_protect, output_protect


class ObservableProtectionTests(unittest.TestCase):
    def test_exact_output_protection_preserves_observables_and_their_noise(self):
        rng = np.random.default_rng(270)
        x = rng.normal(size=(11, 6))
        y = rng.normal(size=(11, 8))
        B = rng.normal(size=(6, 8))
        Q = basis(np.arange(8), [(0, 3), (3, 5)])
        C = output_protect(B, Q)
        np.testing.assert_allclose((y - x @ C) @ Q, y @ Q, atol=1e-12)
        np.testing.assert_allclose((x @ C) @ Q, 0, atol=1e-12)

    def test_orthogonal_complement_is_not_changed_by_output_protection(self):
        rng = np.random.default_rng(270)
        B = rng.normal(size=(6, 8))
        Q = basis(np.arange(8), [(0, 3), (3, 5)])
        P = np.eye(8) - Q @ Q.T
        C = output_protect(B, Q)
        np.testing.assert_allclose(C @ P, B @ P, atol=1e-12)
        self.assertLessEqual(np.linalg.norm(C, 2), np.linalg.norm(B, 2) + 1e-12)

    def test_half_protection_halves_observable_correction(self):
        B = np.arange(24, dtype=float).reshape(3, 8)
        Q = basis(np.arange(8), [(0, 3), (3, 5)])
        C = output_protect(B, Q, 0.5)
        np.testing.assert_allclose(C @ Q, 0.5 * B @ Q, atol=1e-12)

    def test_reference_protection_annihilates_only_specified_subspace(self):
        B = np.arange(12, dtype=float).reshape(4, 3)
        U = np.eye(4)[:, :2]
        C = input_protect(B, U)
        np.testing.assert_allclose(U.T @ C, 0, atol=1e-12)
        np.testing.assert_allclose(C[2:], B[2:], atol=1e-12)
        self.assertLessEqual(np.linalg.norm(C, 2), np.linalg.norm(B, 2) + 1e-12)

    def test_exact_protection_noise_energy_floor(self):
        rng = np.random.default_rng(270)
        x = rng.normal(size=(11, 6))
        y = rng.normal(size=(11, 8))
        Q = basis(np.arange(8), [(0, 3), (3, 5)])
        C = output_protect(rng.normal(size=(6, 8)), Q)
        residual = y - x @ C
        protected = residual @ Q
        rest = residual - protected @ Q.T
        self.assertAlmostEqual(
            np.sum(residual**2), np.sum(protected**2) + np.sum(rest**2)
        )
        self.assertGreaterEqual(np.sum(residual**2) + 1e-12, np.sum((y @ Q) ** 2))


if __name__ == "__main__":
    unittest.main()
