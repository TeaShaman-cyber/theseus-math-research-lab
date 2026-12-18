#!/usr/bin/env python3
"""Exact two-state arithmetic companion to core.lean."""

from fractions import Fraction
import json


def mm(x, y):
    return [
        [sum(x[i][k] * y[k][j] for k in range(len(y)))
         for j in range(len(y[0]))]
        for i in range(len(x))
    ]


def mv(m, v):
    return [sum(m[i][j] * v[j] for j in range(len(v))) for i in range(len(m))]


def negative_control():
    # Same D as the witness, but rates 3 and 1 violate detailed balance
    # (1*3 != 4*1). The kernel survives while symmetry fails.
    L_bad = [[-3, 3], [1, -1]]
    D_bad = [[1, 0], [0, 2]]
    D_bad_inv = [[Fraction(1), 0], [0, Fraction(1, 2)]]
    H_bad = [[-x for x in row] for row in mm(mm(D_bad, L_bad), D_bad_inv)]
    return {
        "H": H_bad,
        "H_transpose": [list(row) for row in zip(*H_bad)],
        "H_symmetric": H_bad == [list(row) for row in zip(*H_bad)],
        "H_D1": mv(H_bad, [1, 2]),
        "detailed_balance_residual": 1 * 3 - 4 * 1,
    }


def main():
    a, b = 1, 2
    L = [[-b * b, b * b], [a * a, -a * a]]
    D = [[a, 0], [0, b]]
    D_inv = [[Fraction(1, a), 0], [0, Fraction(1, b)]]
    minus_similarity = [[-x for x in row] for row in mm(mm(D, L), D_inv)]
    psi = [a, b]
    result = {
        "parameters": {"a": a, "b": b},
        "L": L,
        "H": minus_similarity,
        "H_psi": mv(minus_similarity, psi),
        "stationary_weights": [a * a, b * b],
        "stationary_distribution": [Fraction(a * a, a * a + b * b),
                                     Fraction(b * b, a * a + b * b)],
        "spectrum_L": [0, -(a * a + b * b)],
        "spectrum_H": [0, a * a + b * b],
        "similarity_check": minus_similarity == [
            [b * b, -a * b], [-a * b, a * a]
        ],
        "negative_control": negative_control(),
    }
    assert result["H_psi"] == [Fraction(0), Fraction(0)]
    assert result["similarity_check"]
    print(json.dumps(result, default=str, sort_keys=True))


if __name__ == "__main__":
    main()
