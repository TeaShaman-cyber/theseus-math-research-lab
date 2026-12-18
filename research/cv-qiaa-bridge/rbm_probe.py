#!/usr/bin/env python3
"""Exact finite RBM-to-amplitude sanity probe.

The base 4 makes every unnormalised weight a rational square, so the
wavefunction amplitudes are exact Fractions even though Z need not be a square.
"""

from fractions import Fraction
from itertools import product
import json


def score(v, h):
    # A two-visible/one-hidden toy RBM:
    # visible bias (1,-1), hidden bias 1, couplings (2,-1).
    v0, v1 = v
    return v0 - v1 + h + 2 * v0 * h - v1 * h


def sqrt_weight(s):
    if s >= 0:
        return Fraction(2**s)
    return Fraction(1, 2**(-s))


def main():
    visible = list(product((0, 1), repeat=2))
    hidden = (0, 1)
    states = [(v, h) for v in visible for h in hidden]
    weights = {(v, h): Fraction(4) ** score(v, h) for v, h in states}
    z = sum(weights.values(), Fraction(0))
    probabilities = {state: weight / z for state, weight in weights.items()}

    rows = {}
    for v in visible:
        joint = [probabilities[(v, h)] for h in hidden]
        marginal = sum(joint, Fraction(0))
        amplitudes = [sqrt_weight(score(v, h)) for h in hidden]
        naive_amplitude_sq = sum(amplitudes, Fraction(0)) ** 2 / z
        signed_amplitude_sq = (
            amplitudes[0] - amplitudes[1]
        ) ** 2 / z
        rows["".join(map(str, v))] = {
            "joint_probability_sum": marginal,
            "marginal_probability": marginal,
            "naive_amplitude_sq": naive_amplitude_sq,
            "naive_minus_marginal": naive_amplitude_sq - marginal,
            "signed_phase_amplitude_sq": signed_amplitude_sq,
            "signed_phase_minus_marginal": signed_amplitude_sq - marginal,
        }

    result = {
        "visible_states": len(visible),
        "joint_states": len(states),
        "partition_function": z,
        "wavefunction_norm_squared": sum(probabilities.values(), Fraction(0)),
        "marginal_identity": all(
            row["joint_probability_sum"] == row["marginal_probability"]
            for row in rows.values()
        ),
        "rows": rows,
    }
    assert result["wavefunction_norm_squared"] == 1
    assert result["marginal_identity"]
    print(json.dumps(result, default=str, sort_keys=True))


if __name__ == "__main__":
    main()
