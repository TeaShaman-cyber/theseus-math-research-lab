"""Matched linear versus quadratic residual predictor on TS0036."""

import json
from pathlib import Path
import sys
import numpy as np
from eth_graphite_compare import fit, predict, od, rms, stats
from eth_local_affine import reduce_ir, calibrate, offscore


def residual_features(z, k):
    i, j = np.triu_indices(k)
    return z[:, i] * z[:, j]


def run(p, name, kind):
    assert kind in ("quadratic", "linear_residual")
    load = lambda k: np.load(p / (k + ".npy"), allow_pickle=False)
    y0, y1, nn = load("target0"), load("target1"), load("nn1")
    en = load("energy")
    roi = (en >= 41.5) & (en <= 42.5)
    x0 = np.c_[reduce_ir(load("IR0")), load("camera0")]
    x1 = np.c_[reduce_ir(load("IR1")), load("camera1")]
    c = np.repeat(np.arange(48), 120)
    j = np.tile(np.arange(120), 48)
    tr = (c < 28) if name == "frozen" else (j % 2 == 0) & ((c < 28) | (c >= 36))
    p0, m = fit(x0, y0, tr, 0.001)
    p1 = predict(x1, m)
    mu, sd, keep, _, _ = m
    z0 = (x0[:, keep] - mu) / sd
    z1 = (x1[:, keep] - mu) / sd
    # Input PCA and quadratic feature scaling learned only from training rows.
    _, u = np.linalg.eigh(z0[tr].T @ z0[tr] / tr.sum())
    z0 = z0 @ u[:, -16:][:, ::-1]
    z1 = z1 @ u[:, -16:][:, ::-1]
    y0 = y0.reshape(48, 120, -1).astype(float)
    y1 = y1.reshape(y0.shape).astype(float)
    nn = nn.reshape(y0.shape)
    p0 = p0.reshape(y0.shape)
    p1 = p1.reshape(y0.shape)
    val = slice(28, 36)
    test = slice(36, 48)
    width = 16
    shrink = 1.0 if name == "frozen" else 10.0
    target = y0[test, 1::2]
    actual = y1[test, 1::2]
    base = od(actual, target)
    roi_base = offscore(
        y0[val, 1::2],
        calibrate(y0[val], p0[val], p0[val, 1::2], width, shrink)[0]["affine"],
        roi,
    )
    result = {
        "fit": name,
        "train_rows": int(tr.sum()),
        "width": width,
        "shrink": shrink,
        "validation": [{"k": 0, "lambda": None, "OFF": roi_base}],
        "OFF": {},
        "ON": {},
    }
    residual = (y0 - p0).reshape(-1, y0.shape[-1])[tr]
    candidates = [(roi_base["rms_mOD"], 0, None, p0, p1)]
    for k in (4, 8, 16):
        q0 = residual_features(z0, k) if kind == "quadratic" else z0[:, :k]
        q1 = residual_features(z1, k) if kind == "quadratic" else z1[:, :k]
        qm = q0[tr].mean(0)
        qs = q0[tr].std(0)
        active = qs > 1e-12
        q0 = (q0[:, active] - qm[active]) / qs[active]
        q1 = (q1[:, active] - qm[active]) / qs[active]
        t = q0[tr]
        R = t.T @ t / len(t)
        S = t.T @ residual / len(t)
        for lam in (0.01, 0.1, 1.0, 10.0):
            B = np.linalg.solve(R + lam * np.eye(len(R)), S)
            a = p0 + (q0 @ B).reshape(p0.shape)
            b = p1 + (q1 @ B).reshape(p1.shape)
            v = calibrate(y0[val], a[val], a[val, 1::2], width, shrink)[0]["affine"]
            sc = offscore(y0[val, 1::2], v, roi)
            result["validation"].append({"k": k, "lambda": lam, "OFF": sc})
            if sc["nonpositive"] == 0:
                candidates.append((sc["rms_mOD"], k, lam, a, b))
    # Freeze choice by validation, also report best nonzero candidate even if no gain.
    best = min(candidates, key=lambda v: v[0])
    nonzero = min((v for v in candidates if v[1]), key=lambda v: v[0])
    result["selected"] = {"k": best[1], "lambda": best[2]}
    result["ON"]["NN"] = stats(od(actual, nn[test, 1::2]), base, roi)
    for label, (_, k, lam, a, b) in [
        ("linear", candidates[0]),
        ("best_nonzero", nonzero),
        ("selected", best),
    ]:
        r = calibrate(y0[test], a[test], a[test, 1::2], width, shrink)[0]["affine"]
        ron = calibrate(y0[test], a[test], b[test, 1::2], width, shrink)[0]["affine"]
        off = offscore(target, r, roi)
        off["matched59"] = offscore(target[:, :-1], r[:, :-1], roi)
        off["k"] = k
        off["lambda"] = lam
        off["per_chunk_rms"] = [rms(d) for d in od(target, r)]
        result["OFF"][label] = off
        result["ON"][label] = stats(od(actual, ron), base, roi)
        print(
            name,
            label,
            k,
            lam,
            "OFF",
            off["rms_mOD"],
            off["roi_rms_mOD"],
            "ON",
            result["ON"][label]["pooled_ratio"],
            result["ON"][label]["roi_ratio"],
            result["ON"][label]["relative_map_change"],
            flush=True,
        )
    dest = p / "quadratic-result.json"
    d = json.loads(dest.read_text()) if dest.exists() else {}
    d[name if kind == "quadratic" else name + "_linear_residual"] = result
    dest.write_text(json.dumps(d, indent=2) + "\n")
    print("SELECTED", result["selected"], flush=True)


if __name__ == "__main__":
    run(
        Path(sys.argv[1]),
        sys.argv[2],
        sys.argv[3] if len(sys.argv) > 3 else "quadratic",
    )
