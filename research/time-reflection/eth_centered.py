"""Translation-invariant local residual, fixed-size matched pilot."""

import json
from pathlib import Path
import sys
import numpy as np
from eth_graphite_compare import fit, od, stats
from eth_local_affine import reduce_ir, offscore
from eth_quadratic import residual_features
from eth_variance_floor import get_moments
from eth_witness_budget import model_fit, prediction, reference, metrics


def local_features(anchors, query, quadratic):
    """Difference of centered feature maps, using only even OFF anchors."""
    anchors = anchors[:, ::2]
    out = []
    k = anchors.shape[-1]
    for j in range(60):
        start = max(0, min(j - 7, 44))
        a = anchors[:, start : start + 16]
        mean = a.mean(1)
        z = query[:, j] - mean
        if quadratic:
            A = (a - mean[:, None]).reshape(-1, k)
            out.append(
                residual_features(z, k)
                - residual_features(A, k).reshape(len(a), 16, -1).mean(1)
            )
        else:
            out.append(z)
    return np.stack(out, axis=1)


def fit_residual(features, target):
    x = features.reshape(-1, features.shape[-1])
    y = target.reshape(len(x), -1)
    sd = x.std(0)
    keep = sd > 1e-12
    z = x[:, keep] / sd[keep]
    # No intercept: a zero feature difference gives zero correction.
    B = np.linalg.solve(z.T @ z / len(z) + np.eye(z.shape[1]), z.T @ y / len(z))
    return sd[keep], keep, B


def correction(features, model):
    sd, keep, B = model
    return (features[..., keep] / sd) @ B


def run(p, name):
    load = lambda k: np.load(p / (k + ".npy"), allow_pickle=False)
    y0, y1 = load("target0"), load("target1")
    en = load("energy")
    roi = (en >= 41.5) & (en <= 42.5)
    x0 = np.c_[reduce_ir(load("IR0")), load("camera0")]
    x1 = np.c_[reduce_ir(load("IR1")), load("camera1")]
    c = np.repeat(np.arange(48), 120)
    j = np.tile(np.arange(120), 48)
    tr = (c < 28) if name == "frozen" else (j % 2 == 0) & ((c < 28) | (c >= 36))
    # Reuse the fixed global model's k=8, lambda=1, no new selection.
    m, quad = model_fit(x0, y0, tr, 8, 1.0)
    mu, sd, keep, _, _ = m
    u = quad[0]
    rho = 1.0 if name == "frozen" else 10.0
    y0 = y0.reshape(48, 120, -1).astype(float)
    y1 = y1.reshape(y0.shape).astype(float)

    def pc(x):
        return (((x[:, keep] - mu) / sd) @ u).reshape(-1, 120, 8)

    def base(x, q, y, qmodel=None):
        P = prediction(x, m, qmodel).reshape(y.shape)
        Q = prediction(q, m, qmodel).reshape(y.shape)[:, 1::2]
        return reference(get_moments(y, P), Q, 1e-20, rho)

    z0 = pc(x0)
    z1 = pc(x1)
    r0 = base(x0, x0, y0)
    r1 = base(x0, x1, y0)
    # Only early chunks train residuals; even_all linear base still accesses test even OFF.
    target = (y0[:, 1::2] - r0)[:28]
    models = {}
    features = {}
    for label, q in (("local_linear", False), ("local_quadratic", True)):
        F = local_features(z0, z0[:, 1::2], q)
        G = local_features(z0, z1[:, 1::2], q)
        models[label] = fit_residual(F[:28], target)
        features[label] = (F, G)
    references = {
        "linear": (r0, r1),
        "global_quadratic": (base(x0, x0, y0, quad), base(x0, x1, y0, quad)),
    }
    for label, (F, G) in features.items():
        references[label] = (
            r0 + correction(F, models[label]),
            r1 + correction(G, models[label]),
        )
    val = slice(28, 36)
    test = slice(36, 48)
    off = y0[:, 1::2]
    on = y1[:, 1::2]
    raw = od(on[test], off[test])
    out = {
        "fit": name,
        "rho": rho,
        "k": 8,
        "lambda": 1.0,
        "residual_training_rows": 28 * 60,
        "models": {},
    }
    X = x0[4320:].astype(float)
    Q = x1[4320:].astype(float)
    Y = y0[test]
    for label, (a, b) in references.items():
        if np.any(a <= 0) or np.any(b <= 0):
            out["models"][label] = {"nonpositive": int((a <= 0).sum() + (b <= 0).sum())}
            continue
        row = {
            "validation_OFF": offscore(off[val], a[val], roi),
            "test_OFF": offscore(off[test], a[test], roi),
            "test_ON": stats(od(on[test], b[test]), raw, roi),
            "scenarios": {},
        }
        for kind in ("offset_common", "offset_ON", "gain_common", "gain_ON"):
            A = X.copy()
            B = Q.copy()
            if kind == "offset_common":
                A += 0.5
                B += 0.5
            if kind == "offset_ON":
                B += 0.5
            if kind == "gain_common":
                A *= 1.001
                B *= 1.001
            if kind == "gain_ON":
                B *= 1.001
            R = base(A, B, Y, quad if label == "global_quadratic" else None)
            if label in models:
                F = local_features(pc(A), pc(B)[:, 1::2], label == "local_quadratic")
                R += correction(F, models[label])
            row["scenarios"][kind] = metrics(b[test], R, roi)
        out["models"][label] = row
        print(
            name,
            label,
            "val",
            row["validation_OFF"]["rms_mOD"],
            "OFF",
            row["test_OFF"]["rms_mOD"],
            "ROI",
            row["test_OFF"]["roi_rms_mOD"],
            "ON",
            row["test_ON"]["pooled_ratio"],
            "offset",
            row["scenarios"]["offset_common"]["rms_mOD"],
            "ONoffset",
            row["scenarios"]["offset_ON"]["rms_mOD"],
            flush=True,
        )
    dest = p / "centered-result.json"
    d = json.loads(dest.read_text()) if dest.exists() else {}
    d[name] = out
    dest.write_text(json.dumps(d, indent=2) + "\n")


if __name__ == "__main__":
    run(Path(sys.argv[1]), sys.argv[2])
