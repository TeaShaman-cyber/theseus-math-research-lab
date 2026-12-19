import cmath
import json
import math


def free_envelope(delta, tau):
    return 1.0 / math.sqrt(1.0 + (delta / tau) ** 2)


def matvec_diag(phases, vector):
    return [phase * value for phase, value in zip(phases, vector)]


def u_power(phases, exponent):
    return [cmath.exp(1j * exponent * phase) for phase in phases]


def gauge_check():
    phases = (0.071, 0.143)
    q = {0: [1+.2j, -.3+.7j], 1: [.4-.5j, .8+.1j],
         2: [-.2+.9j, .6-.4j], 3: [.7+.3j, -.8+.2j]}
    k = {0: [.2-.8j, .9+.1j], 1: [-.6+.4j, .5+.7j],
         2: [.3+.6j, -.2-.9j], 3: [.8-.1j, .1+.5j]}

    def inner(x, y):
        return sum(a.conjugate() * b for a, b in zip(x, y))

    errors = []
    for i in range(4):
        qp = matvec_diag(u_power(phases, -i), q[i])
        for j in range(i + 1):
            kp = matvec_diag(u_power(phases, -j), k[j])
            evolved = matvec_diag(u_power(phases, i-j), k[j])
            errors.append(inner(q[i], evolved) - inner(qp, kp))
    return max(abs(e) for e in errors)


def main():
    z = 1 + 2j
    phase = cmath.exp(-1j * .73)
    alpha = 2 + 0j
    result = {
        "free_at_99999_tau_1": free_envelope(99999, 1),
        "constant_to_free_ratio": 1 / free_envelope(99999, 1),
        "global_phase_intensity_difference": abs(abs(z)**2 - abs(z*phase)**2),
        "coherent_overlap_theta_0": math.exp(-abs(alpha-alpha)**2),
        "coherent_overlap_theta_pi": math.exp(-abs(alpha-alpha*cmath.exp(-1j*math.pi))**2),
        "fixed_unitary_gauge_max_error": gauge_check(),
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
