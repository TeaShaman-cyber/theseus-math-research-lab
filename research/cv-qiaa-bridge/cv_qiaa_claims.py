#!/usr/bin/env python3
"""Independent checks for the concrete CV-QIAA claims in Yuri's thread."""

import cmath
import json
import math


def free_envelope(delta, tau):
    return 1.0 / math.sqrt(1.0 + (delta / tau) ** 2)


def matvec_diag(phases, vector):
    return [phase * value for phase, value in zip(phases, vector)]


def u_power(phases, exponent):
    return [cmath.exp(1j * exponent * phase) for phase in phases]


def max_abs(values):
    return max((abs(value) for value in values), default=0.0)


def gauge_identity_check():
    phases = (0.071, 0.143)
    q = {
        0: [1.0 + 0.2j, -0.3 + 0.7j],
        1: [0.4 - 0.5j, 0.8 + 0.1j],
        2: [-0.2 + 0.9j, 0.6 - 0.4j],
        3: [0.7 + 0.3j, -0.8 + 0.2j],
    }
    k = {
        0: [0.2 - 0.8j, 0.9 + 0.1j],
        1: [-0.6 + 0.4j, 0.5 + 0.7j],
        2: [0.3 + 0.6j, -0.2 - 0.9j],
        3: [0.8 - 0.1j, 0.1 + 0.5j],
    }

    def inner(x, y):
        return sum(xi.conjugate() * yi for xi, yi in zip(x, y))

    direct = []
    transformed = []
    for i in range(4):
        q_prime = matvec_diag(u_power(phases, -i), q[i])
        for j in range(i + 1):
            k_prime = matvec_diag(u_power(phases, -j), k[j])
            evolved_k = matvec_diag(u_power(phases, i - j), k[j])
            direct.append(inner(q[i], evolved_k))
            transformed.append(inner(q_prime, k_prime))
    errors = [x - y for x, y in zip(direct, transformed)]
    return {
        "samples": len(errors),
        "max_complex_error": max_abs(errors),
        "allclose_at_1e-12": max_abs(errors) < 1e-12,
    }


def main():
    z = 1.0 + 2.0j
    theta = 0.73
    global_phase = cmath.exp(-1j * theta)
    alpha = 2.0 + 0.0j
    overlap_theta_0 = math.exp(-abs(alpha - alpha) ** 2)
    overlap_theta_pi = math.exp(-abs(alpha - alpha * cmath.exp(-1j * math.pi)) ** 2)

    result = {
        "free_envelope_tau_1": {
            "delta_1": free_envelope(1, 1),
            "delta_99999": free_envelope(99999, 1),
            "constant_head_value": 1.0,
            "constant_to_free_ratio_at_99999": 1.0 / free_envelope(99999, 1),
        },
        "global_phase_under_intensity_readout": {
            "before_abs_squared": abs(z) ** 2,
            "after_abs_squared": abs(z * global_phase) ** 2,
            "absolute_difference": abs(abs(z) ** 2 - abs(z * global_phase) ** 2),
        },
        "coherent_state_overlap": {
            "alpha_q": "2",
            "alpha_k": "2",
            "theta_0": overlap_theta_0,
            "theta_pi": overlap_theta_pi,
            "theta_pi_formula": "exp(-16)",
        },
        "fixed_unitary_gauge_transform": gauge_identity_check(),
    }
    assert result["global_phase_under_intensity_readout"]["absolute_difference"] < 1e-12
    assert result["coherent_state_overlap"]["theta_0"] == 1.0
    assert result["fixed_unitary_gauge_transform"]["allclose_at_1e-12"]
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
