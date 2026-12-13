"""Small deterministic tests for local reference calibration."""

import unittest
import numpy as np
from eth_local_affine import calibrate


class LocalAffineTests(unittest.TestCase):
    def test_exact_affine_calibration(self):
        p = np.arange(120, dtype=float)[None, :, None] + 1
        y = 1.5 * p + 7
        r, slopes = calibrate(y, p, p[:, 1::2], 16, 0)
        np.testing.assert_allclose(r["affine"], y[:, 1::2], atol=1e-12)
        np.testing.assert_allclose(slopes, 1.5, atol=1e-12)

    def test_odd_targets_are_not_used_as_anchors(self):
        p = np.arange(120, dtype=float)[None, :, None] + 1
        y = 1.3 * p + 3
        r, a = calibrate(y, p, p[:, 1::2], 16, 1)
        y[:, 1::2] += 1e6
        p[:, 1::2] -= 1e6
        # Freeze the requested prediction, changing only excluded source rows.
        q = np.arange(2, 121, 2, dtype=float)[None, :, None]
        r2, a2 = calibrate(y, p, q, 16, 1)
        for k in r:
            np.testing.assert_array_equal(r[k], r2[k])
        np.testing.assert_array_equal(a, a2)

    def test_constant_predictor_uses_anchor_mean(self):
        p = np.ones((1, 120, 2))
        y = 5 * p
        r, a = calibrate(y, p, p[:, 1::2], 16, 1)
        np.testing.assert_array_equal(a, 1)
        np.testing.assert_array_equal(r["affine"], 5)

    def test_slope_shrinkage_and_bounds(self):
        p = np.arange(120, dtype=float)[None, :, None] + 1
        y = 1.5 * p + 7
        _, a = calibrate(y, p, p[:, 1::2], 16, 1)
        np.testing.assert_allclose(a, 1.25, atol=1e-12)
        _, b = calibrate(10 * p, p, p[:, 1::2], 16, 0)
        np.testing.assert_array_equal(b, 2)
        _, c = calibrate(-p, p, p[:, 1::2], 16, 0)
        np.testing.assert_array_equal(c, 0)


if __name__ == "__main__":
    unittest.main()
