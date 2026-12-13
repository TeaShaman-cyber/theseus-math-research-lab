"""Exploratory two-feature, anchor-conditioned null experiment for issue 239."""

import argparse
import hashlib
import json
import math
import platform
from collections import Counter
from fractions import Fraction

import numpy as np
from sympy import __version__ as sympy_version
from sympy import pi

DIVISORS = np.array([d for d in range(1, 4591) if 999999 % d == 0])
LOG_FACTORIAL = np.array([math.lgamma(i + 1) for i in range(37)])


def pi_digits():
    prefixes = [str(pi.evalf(n)).replace(".", "")[:1530] for n in (1560, 1600)]
    if prefixes[0] != prefixes[1]:
        raise ArithmeticError("pi precision disagreement")
    return prefixes[0]


def digit_facts(s):
    if len(s) != 1530 or not s.isascii() or not s.isdigit():
        raise ValueError("expected 1530 decimal digits")
    blocks = [s[i:i + 6] for i in range(0, 1530, 6)]
    prefix = s[1:28]
    return {
        "center": blocks[127],
        "segment_sums": [sum(map(int, s[i:i + 510])) for i in range(0, 1530, 510)],
        "triple_positions": [i + 1 for i in range(1528) if s[i:i + 3] == "111"],
        "triple_blocks": [i + 1 for i, b in enumerate(blocks) if "111" in b],
        "palindromes": [prefix[i:i + 3] for i in range(25) if prefix[i] == prefix[i + 2]],
        "prefix_counts": [prefix.count(str(d)) for d in range(10)],
        "mirrored_equal": sum(a == b for a, b in zip(blocks[:127], blocks[:127:-1])),
        "sha256": hashlib.sha256(s.encode()).hexdigest(),
    }


def anchor_digits(data):
    data[:, 0] = 3
    data[:, 762:768] = 9


def progression_scores(data):
    sums = data.reshape(-1, 3, 510).sum(axis=2)
    d1, d2 = np.diff(sums, axis=1).T
    gap = abs(d1 - d2)
    fixed = -np.maximum.reduce([abs(d1 - 39), abs(d2 - 39), gap])
    adaptive = -np.maximum(
        np.maximum(abs(d1[:, None] - DIVISORS), abs(d2[:, None] - DIVISORS)).min(axis=1),
        gap,
    )
    return fixed, adaptive


def histogram_scores(data):
    counts = np.zeros((len(data), 10), dtype=np.int16)
    row = np.arange(len(data))
    adaptive = np.full(len(data), -np.inf)
    fixed = None
    for n in range(1, 37):
        counts[row, data[:, n]] += 1
        if n < 18:
            continue
        labeled = n * math.log(10) - LOG_FACTORIAL[n] + LOG_FACTORIAL[np.sort(counts, axis=1)].sum(axis=1)
        if n == 27:
            fixed = np.round(labeled, 12)
        multiplicities = np.sort((counts[:, :, None] == counts[:, None, :]).sum(axis=2), axis=1)
        log_permutations = LOG_FACTORIAL[10] - (LOG_FACTORIAL[multiplicities] / multiplicities).sum(axis=1)
        adaptive = np.maximum(adaptive, np.round(labeled - log_permutations, 12))
    return fixed, adaptive


def feature_scores(data):
    a, b = progression_scores(data)
    c, d = histogram_scores(data)
    return np.column_stack((a, c)), np.column_stack((b, d))


def count_profiles(n, k, cap):
    """Enumerate nonincreasing count vectors of length k and total n."""
    if k == 0:
        if n == 0:
            yield ()
        return
    for x in range(min(n, cap), -1, -1):
        if n - x <= x * (k - 1):
            for rest in count_profiles(n - x, k - 1, x):
                yield (x,) + rest


def exact_labeled_histogram_tail(counts):
    """Probability mass of all labeled histograms no likelier than counts."""
    n, k = sum(counts), len(counts)
    factorial = [math.factorial(i) for i in range(max(n, k) + 1)]
    threshold = math.prod(factorial[i] for i in counts)
    total = tail = 0
    for profile in count_profiles(n, k, n):
        denominator = math.prod(factorial[i] for i in profile)
        multiplicity = factorial[k] // math.prod(factorial[i] for i in Counter(profile).values())
        weight = multiplicity * (factorial[n] // denominator)
        total += weight
        if denominator >= threshold:
            tail += weight
    if total != k ** n:
        raise ArithmeticError("incomplete histogram enumeration")
    return Fraction(tail, total)


def tail_probability(calibration, observed):
    ordered = np.sort(calibration)
    return (len(ordered) - np.searchsorted(ordered, observed, side="left") + 1) / (len(ordered) + 1)


def combined(calibration, data):
    return sum(-np.log10(tail_probability(calibration[:, i], data[:, i])) for i in range(2))


def simulate(rng, n):
    fixed, adaptive = [], []
    for start in range(0, n, 2048):
        data = rng.integers(0, 10, size=(min(2048, n - start), 1530), dtype=np.int16)
        anchor_digits(data)
        f, a = feature_scores(data)
        fixed.append(f)
        adaptive.append(a)
    return np.concatenate(fixed), np.concatenate(adaptive)


def experiment(n, seed):
    s = pi_digits()
    facts = digit_facts(s)
    observed = feature_scores(np.array([list(map(int, s))], dtype=np.int16))
    rng = np.random.default_rng(seed)
    calibration = simulate(rng, n)
    control = simulate(rng, n)
    results = {}
    for name, cal, test, obs in zip(("fixed", "adaptive"), calibration, control, observed):
        score = combined(cal, obs)[0]
        exceed = int(np.count_nonzero(combined(cal, test) >= score))
        results[name] = {
            "observed_features": obs[0].tolist(),
            "marginal_tail": [float(tail_probability(cal[:, i], obs[:, i])[0]) for i in range(2)],
            "score": float(score),
            "exceedances": exceed,
            "p_smoothed": (exceed + 1) / (n + 1),
        }
    return {
        "scope": "exploratory two-feature model, not global historical search",
        "seed": seed,
        "calibration_n": n,
        "test_n": n,
        "python": platform.python_version(),
        "numpy": np.__version__,
        "sympy": sympy_version,
        "facts": facts,
        "exact_fixed_histogram_tail": str(exact_labeled_histogram_tail(facts["prefix_counts"])),
        "results": results,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int, default=100000)
    parser.add_argument("--seed", type=int, default=239)
    args = parser.parse_args()
    if args.n < 1:
        parser.error("--n must be positive")
    print(json.dumps(experiment(args.n, args.seed), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
