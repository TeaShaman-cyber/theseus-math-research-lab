"""Synthetic quadratic-response identifiability; no measured detector calibration."""

import json
from pathlib import Path
import numpy as np


def quadratic_difference(H, m, d, A):
    # A contains zero-mean anchor deviations around m.
    return float(2 * m @ H @ d + d @ H @ d - np.mean(np.einsum("ni,ij,nj->n", A, H, A)))


def projected_difference(H, m, d, A, P):
    # Remove nuisance only from absolute state, not measured differences.
    return quadratic_difference(H, P @ m, d, A)


def sensitivity(H, d, U, P):
    # U has orthonormal columns; P is an orthogonal projector.
    return 2 * U.T @ P @ H @ d


def calibration_map(T, B):
    # Numerical row-space test, not an exact rank certificate.
    K = T @ np.linalg.pinv(B, rcond=1e-12)
    return K if np.allclose(K @ B, T, rtol=1e-10, atol=1e-12) else None


def study():
    H = np.array([[2.0, 1.0, 1.0], [1.0, 3.0, -1.0], [1.0, -1.0, 2.0]])
    U = np.eye(3)[:, :2]
    P = np.eye(3) - U @ U.T
    m = np.array([3.0, 2.0, 4.0])
    d = np.array([0.0, 0.0, 1.0])
    A = np.array([[0.0, 0.0, 0.5], [0.0, 0.0, -0.5]])
    u = np.array([2.0, -1.0])
    obs = m + U @ u
    T = np.stack(
        [sensitivity(H, d, U, np.eye(3)), sensitivity(H, np.eye(3)[0], U, np.eye(3))]
    )
    s = T[:1]
    B = np.array([[1.0, -1.0]])
    K = calibration_map(s, B)
    stable = projected_difference(H, obs, d, A, P)
    baseline = {
        "true": quadratic_difference(H, m, d, A),
        "uncorrected": quadratic_difference(H, obs, d, A),
        "full_centering": quadratic_difference(H, np.zeros(3), d, A),
        "selective": stable,
        "selective_plus_independent_calibration": stable + float((K @ B @ U.T @ m)[0]),
        "stable_state_only_true": quadratic_difference(H, P @ m, d, A),
        "stable_state_only_selective": projected_difference(H, P @ m + U @ u, d, A, P),
    }
    # Two indistinguishable states (including same blind auxiliary reading).
    v = np.array([1.0, -1.0])
    blind = np.array([[1.0, 1.0]])
    worlds = []
    for sign in (-1, 1):
        state = m + sign * U @ v
        offset = u - sign * v
        worlds.append(
            {
                "state": state.tolist(),
                "offset": offset.tolist(),
                "observed": (state + U @ offset).tolist(),
                "blind_calibration": (blind @ U.T @ state).tolist(),
                "targeted_calibration": (B @ U.T @ state).tolist(),
                "response": quadratic_difference(H, state, d, A),
            }
        )
    # Exact support radius for scalar response with offset in unit ball.
    t = s[0]
    unit = t / np.linalg.norm(t)
    endpoints = [
        quadratic_difference(H, obs + sign * U @ unit, d, A) for sign in (-1, 1)
    ]
    center = quadratic_difference(H, obs, d, A)
    assert np.allclose(
        endpoints, [center - np.linalg.norm(t), center + np.linalg.norm(t)]
    )
    calibration = []
    for name, C in (
        ("targeted", B),
        ("blind", blind),
        ("two_independent", np.eye(2)),
        ("near_parallel_1e-2", np.array([[1.0, -1.0], [1.0, -0.99]])),
        ("near_parallel_1e-4", np.array([[1.0, -1.0], [1.0, -0.9999]])),
    ):
        one = calibration_map(s, C)
        two = calibration_map(T, C)
        calibration.append(
            {
                "name": name,
                "B": C.tolist(),
                "one_recoverable": one is not None,
                "two_recoverable": two is not None,
                "one_noise_gain": float(np.linalg.norm(one, 2))
                if one is not None
                else None,
                "two_noise_gain": float(np.linalg.norm(two, 2))
                if two is not None
                else None,
            }
        )
    # One-dimensional true nuisance and a rotated estimated nuisance.
    # H=I,d=e2, physical stable state m=e2, offsets alpha*e1, |alpha|<=1.
    angles = []
    e = np.eye(2)
    for degrees in (0, 1, 5, 15, 30, 45, 60, 90):
        th = np.deg2rad(degrees)
        V = np.array([[np.cos(th)], [np.sin(th)]])
        Ph = np.eye(2) - V @ V.T
        t = sensitivity(e, e[1], e[:, :1], Ph)[0]
        bias = float(2 * (Ph @ e[1] - e[1]) @ e[1])
        angles.append(
            {
                "degrees": degrees,
                "worst_offset_error": float(abs(t)),
                "zero_offset_bias": bias,
                "worst_total_error": float(abs(bias) + abs(t)),
                "angle_bound": float(2 * np.sin(th)),
            }
        )
    # Randomized exact-identity checks (FP64), not a physical simulation.
    rng = np.random.default_rng(270)
    max_invariance_error = 0.0
    max_radius_error = 0.0
    for _ in range(512):
        M = rng.normal(size=(5, 5))
        M = (M + M.T) / 2
        V = np.linalg.qr(rng.normal(size=(5, 2)))[0]
        J = np.eye(5) - V @ V.T
        x = rng.normal(size=5)
        z = rng.normal(size=5)
        anchors = rng.normal(size=(8, 5))
        anchors -= anchors.mean(0)
        e = rng.normal(size=2)
        r = projected_difference(M, x, z, anchors, J)
        R = projected_difference(M, x + V @ e, z, anchors, J)
        max_invariance_error = max(max_invariance_error, abs(r - R))
        t = sensitivity(M, z, V, np.eye(5))
        e = t / np.linalg.norm(t)
        r = quadratic_difference(M, x, z, anchors)
        R = quadratic_difference(M, x + V @ e, z, anchors)
        max_radius_error = max(max_radius_error, abs((R - r) - np.linalg.norm(t)))
    return {
        "scope": "synthetic only",
        "H": H.tolist(),
        "U": U.tolist(),
        "m": m.tolist(),
        "d": d.tolist(),
        "anchors": A.tolist(),
        "offset": u.tolist(),
        "response_map": T.tolist(),
        "baseline": baseline,
        "indistinguishable_worlds": worlds,
        "unit_ball": {
            "center": center,
            "radius": float(np.linalg.norm(s[0])),
            "endpoints": endpoints,
        },
        "calibration": calibration,
        "subspace_mismatch": angles,
        "identity_checks": {
            "seed": 270,
            "cases": 512,
            "max_invariance_error": max_invariance_error,
            "max_radius_error": max_radius_error,
        },
    }


if __name__ == "__main__":
    result = study()
    Path(__file__).with_name("nuisance-identifiability-result.json").write_text(
        json.dumps(result, indent=2, allow_nan=False) + "\n"
    )
    print(json.dumps(result, indent=2, allow_nan=False))
