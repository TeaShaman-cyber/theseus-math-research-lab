"""Empirical second-moment envelopes of affine-cancelling OFF contrasts."""

from itertools import combinations
import json
from pathlib import Path
import sys
import numpy as np
from eth_linear_pilot import mapped_npz


def basis(n):
    return np.linalg.qr(np.column_stack((np.ones(n), np.arange(n))), mode="complete")[
        0
    ][:, 2:]


def gram(x):
    return x.T @ x / len(x)


def upper_factor(C, D):
    L = np.linalg.cholesky(C)
    X = np.linalg.solve(L, D)
    M = np.linalg.solve(L, X.T).T
    return float(np.linalg.eigvalsh((M + M.T) / 2)[-1])


def patterns(n):
    names = []
    weights = []
    for m in range(1, n):
        for r in combinations(range(n), m):
            if 2 * sum(r) != m * (n - 1):
                continue
            names.append("".join("R" if i in r else "S" for i in range(n)))
            weights.append([-1 / m if i in r else 1 / (n - m) for i in range(n)])
    return names, np.asarray(weights)


def study(x):
    # x: chunks x nonoverlapping windows x order positions
    Q = basis(x.shape[-1])
    y = (x - x.mean(-1, keepdims=True)) @ Q
    C = np.stack([gram(t) for t in y])
    base = C[:24].mean(0)
    factors = np.array([upper_factor(base, c) for c in C])
    train = float(max(factors[:24]))
    calibrated = float(max(factors[:31]))
    names, W = patterns(x.shape[-1])
    V = W @ Q
    risks = np.einsum("pi,cij,pj->cp", V, C, V)
    nominal = risks[:24].mean(0)
    assert np.all(nominal > 0)
    ratio = risks / nominal
    # Compare model-free full-subspace bound vs a fixed finite catalogue.
    direct_train = ratio[:24].max(0)
    direct_cal = ratio[:31].max(0)
    test = risks[31:]
    fixed = int(np.argmin(nominal))
    robust = int(np.argmin(risks[:31].max(0)))
    pooled = test.mean(0)
    tol = 1e-10
    return {
        "windows_per_chunk": x.shape[1],
        "dimension": Q.shape[1],
        "catalogue_size": len(names),
        "base_eigenvalues": np.linalg.eigvalsh(base).tolist(),
        "factors": factors.tolist(),
        "train_factor": train,
        "calibrated_factor": calibrated,
        "test_pooled_factor": upper_factor(base, C[31:].mean(0)),
        "train_bound_test_chunks": int(np.sum(factors[31:] <= train * (1 + tol))),
        "cal_bound_test_chunks": int(np.sum(factors[31:] <= calibrated * (1 + tol))),
        "nominal_catalogue_coverage": float(np.mean(ratio[31:] <= 1 + tol)),
        "matrix_train_catalogue_coverage": float(
            np.mean(ratio[31:] <= train * (1 + tol))
        ),
        "matrix_cal_catalogue_coverage": float(
            np.mean(ratio[31:] <= calibrated * (1 + tol))
        ),
        "direct_train_catalogue_coverage": float(
            np.mean(ratio[31:] <= direct_train * (1 + tol))
        ),
        "direct_cal_catalogue_coverage": float(
            np.mean(ratio[31:] <= direct_cal * (1 + tol))
        ),
        "max_test_direct_cal_ratio": float(np.max(ratio[31:] / direct_cal)),
        "nominal_plan": names[fixed],
        "robust_plan": names[robust],
        "oracle_test_plan": names[int(np.argmin(pooled))],
        "nominal_plan_test_regret": float(pooled[fixed] / min(pooled)),
        "robust_plan_test_regret": float(pooled[robust] / min(pooled)),
        "nominal_plan_worst_chunk_regret": float(max(test[:, fixed] / test.min(1))),
        "robust_plan_worst_chunk_regret": float(max(test[:, robust] / test.min(1))),
        "median_matrix_to_direct_cal_bound": float(np.median(calibrated / direct_cal)),
    }


def run(src):
    ids = mapped_npz(src, "identifiers")
    off = np.flatnonzero(ids[:, 0] == 0)
    assert len(off) == 32800
    ii = off.reshape(41, 80, 10)
    assert np.all(np.diff(ii, axis=-1) == 1)
    assert np.array_equal(
        ids[ii, 1], np.broadcast_to(np.arange(41)[:, None, None], ii.shape)
    )
    assert np.array_equal(
        ids[ii, 2], np.broadcast_to(np.arange(80)[None, :, None], ii.shape)
    )
    en = mapped_npz(src, "XUV_energy_eV")
    roi = (en >= 41.5) & (en <= 42.5)
    assert np.any(roi)
    x = mapped_npz(src, "XUV_spectra")
    ir = mapped_npz(src, "IR_spectra")
    cam = mapped_npz(src, "CAMERA_images")
    edge = mapped_npz(src, "XUV_edge_spectra")
    channels = {k: [] for k in ("XUV", "XUV_ROI", "SHG", "NIR", "camera", "edge")}
    for j in range(41):
        u = x[ii[j]]
        v = ir[ii[j]]
        channels["XUV"].append(u.mean(-1))
        channels["XUV_ROI"].append(u[..., roi].mean(-1))
        channels["SHG"].append(v[..., :61].mean(-1))
        channels["NIR"].append(v[..., 61:].mean(-1))
        channels["camera"].append(cam[ii[j]].mean((-1, -2)))
        channels["edge"].append(edge[ii[j]].mean(-1))
    out = {
        "dataset": "TS0012",
        "scope": "OFF archive-order proxy; no physical schedule intervention",
        "train": [0, 23],
        "calibration": [24, 30],
        "test": [31, 40],
        "channels": {},
    }
    for name, signal in channels.items():
        a = np.asarray(signal)
        assert a.shape == (41, 80, 10) and np.isfinite(a).all()
        out["channels"][name] = {}
        for level, data in (
            ("exposure", a),
            ("block_mean", a.mean(-1)[:, :72].reshape(41, 6, 12)),
        ):
            r = study(data)
            out["channels"][name][level] = r
            print(
                name,
                level,
                "factors",
                round(r["train_factor"], 3),
                round(r["calibrated_factor"], 3),
                round(max(r["factors"][31:]), 3),
                "chunks",
                r["cal_bound_test_chunks"],
                "coverage",
                round(r["direct_cal_catalogue_coverage"], 4),
                round(r["matrix_cal_catalogue_coverage"], 4),
                "regret",
                round(r["nominal_plan_test_regret"], 3),
                round(r["robust_plan_test_regret"], 3),
                flush=True,
            )
    return out


if __name__ == "__main__":
    p = Path(sys.argv[1])
    out = run(p / "TS0012.npz")
    (p / "envelope-result.json").write_text(
        json.dumps(out, indent=2, allow_nan=False) + "\n"
    )
