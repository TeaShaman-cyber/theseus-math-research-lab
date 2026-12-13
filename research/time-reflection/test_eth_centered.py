"""Tests of translation-invariant residual features."""

import unittest
import numpy as np
from eth_centered import local_features


class CenteredTests(unittest.TestCase):
    def test_common_translation(self):
        rng = np.random.default_rng(42)
        anchors = rng.normal(size=(2, 120, 8))
        query = rng.normal(size=(2, 60, 8))
        e = rng.normal(size=8)
        for quadratic in (False, True):
            np.testing.assert_allclose(
                local_features(anchors, query, quadratic),
                local_features(anchors + e, query + e, quadratic),
                atol=1e-13,
            )

    def test_constant_window(self):
        a = np.ones((1, 120, 8))
        q = np.ones((1, 60, 8))
        for quadratic in (False, True):
            self.assertTrue(np.all(local_features(a, q, quadratic) == 0))

    def test_odd_rows_not_anchors(self):
        rng = np.random.default_rng(1)
        a = rng.normal(size=(1, 120, 8))
        q = rng.normal(size=(1, 60, 8))
        b = a.copy()
        b[:, 1::2] += 1e6
        np.testing.assert_array_equal(
            local_features(a, q, True), local_features(b, q, True)
        )


if __name__ == "__main__":
    unittest.main()
