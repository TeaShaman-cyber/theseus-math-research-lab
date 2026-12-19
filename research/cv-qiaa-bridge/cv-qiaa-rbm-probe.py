from fractions import Fraction
from itertools import product
import json


def score(v, h):
    v0, v1 = v
    return v0 - v1 + h + 2 * v0 * h - v1 * h


def sqrt_weight(s):
    return Fraction(2**s) if s >= 0 else Fraction(1, 2**(-s))


def main():
    visible = list(product((0, 1), repeat=2))
    hidden = (0, 1)
    states = [(v, h) for v in visible for h in hidden]
    weights = {(v, h): Fraction(4) ** score(v, h) for v, h in states}
    z = sum(weights.values(), Fraction(0))
    p = {state: weight / z for state, weight in weights.items()}
    rows = {}
    for v in visible:
        marginal = sum((p[(v, h)] for h in hidden), Fraction(0))
        amps = [sqrt_weight(score(v, h)) for h in hidden]
        naive = sum(amps, Fraction(0)) ** 2 / z
        signed = (amps[0] - amps[1]) ** 2 / z
        rows["".join(map(str, v))] = {
            "marginal": marginal,
            "naive_amplitude_sq": naive,
            "naive_minus_marginal": naive - marginal,
            "signed_phase_amplitude_sq": signed,
            "signed_phase_minus_marginal": signed - marginal,
        }
    result = {
        "partition_function": z,
        "wavefunction_norm_squared": sum(p.values(), Fraction(0)),
        "rows": rows,
    }
    assert result["wavefunction_norm_squared"] == 1
    print(json.dumps(result, default=str, sort_keys=True))


if __name__ == "__main__":
    main()
