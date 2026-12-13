import unittest
from fractions import Fraction

import numpy as np

from tools.research.feynman_pattern import (
    anchor_digits,
    digit_facts,
    exact_labeled_histogram_tail,
    experiment,
    feature_scores,
    histogram_scores,
    pi_digits,
    tail_probability,
)


class FeynmanPatternTest(unittest.TestCase):
    def test_reproduction(self):
        facts = digit_facts(pi_digits())
        self.assertEqual(facts["center"], "999999")
        self.assertEqual(facts["segment_sums"], [2262, 2301, 2341])
        self.assertEqual(facts["triple_positions"], [154, 984])
        self.assertEqual(facts["triple_blocks"], [26])
        self.assertEqual(facts["palindromes"], ["141", "535", "979", "323", "626", "383"])

    def test_anchor_only_changes_required_digits(self):
        source = np.zeros((2, 1530), dtype=np.int16)
        anchor_digits(source)
        self.assertEqual(source[:, 0].tolist(), [3, 3])
        self.assertTrue(np.all(source[:, 762:768] == 9))
        self.assertEqual(source.sum(axis=1).tolist(), [57, 57])

    def test_tail_probability_includes_ties_and_smoothing(self):
        result = tail_probability(np.array([1., 2., 2., 3.]), np.array([2., 4.]))
        np.testing.assert_allclose(result, [0.8, 0.2])

    def test_adaptive_progression_never_worse_than_fixed(self):
        data = np.array([list(map(int, pi_digits()))], dtype=np.int16)
        fixed, adaptive = feature_scores(data)
        self.assertEqual(fixed.shape, (1, 2))
        self.assertEqual(adaptive.shape, (1, 2))
        self.assertEqual(fixed[0, 0], -1)
        self.assertGreaterEqual(adaptive[0, 0], fixed[0, 0])

    def test_histogram_label_permutation_invariance(self):
        data = np.array([list(map(int, pi_digits()))], dtype=np.int16)
        original = histogram_scores(data)
        relabeled = histogram_scores((data + 1) % 10)
        np.testing.assert_array_equal(original, relabeled)

    def test_exact_histogram_tail(self):
        counts = [0, 2, 3, 6, 3, 3, 3, 1, 3, 3]
        self.assertEqual(
            exact_labeled_histogram_tail(counts),
            Fraction(2983009114738994606509, 6250000000000000000000),
        )

    def test_bad_digit_inputs_rejected(self):
        for s in ("3", "x" * 1530, "３" * 1530):
            with self.subTest(s=s[:1]), self.assertRaises(ValueError):
                digit_facts(s)

    def test_exact_histogram_tail_for_two_fair_digits(self):
        self.assertEqual(exact_labeled_histogram_tail([2, 0]), Fraction(1, 2))
        self.assertEqual(exact_labeled_histogram_tail([1, 1]), Fraction(1))

    def test_small_experiment_seed_reproducibility(self):
        first = experiment(32, 239)
        self.assertEqual(first, experiment(32, 239))
        for result in first["results"].values():
            self.assertGreaterEqual(result["exceedances"], 0)
            self.assertLessEqual(result["exceedances"], 32)
            self.assertEqual(result["p_smoothed"], (result["exceedances"] + 1) / 33)
