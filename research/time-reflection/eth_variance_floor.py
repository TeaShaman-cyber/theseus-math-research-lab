"""Exploratory variance-floor trade-off under hypothetical local intensity errors."""

import json
from pathlib import Path
import sys
import numpy as np
from eth_graphite_compare import fit, predict, od, stats
from eth_local_affine import reduce_ir, offscore


def moments(p, y):
    mx = p.mean(1)
    my = y.mean(1)
    x = p - mx[:, None]
    z = y - my[:, None]
    return {
        "mx": mx,
        "my": my,
        "v": np.mean(x * x, axis=1),
        "c": np.mean(x * z, axis=1),
        "w": np.mean(z * z, axis=1),
    }


def slope(c, v, t, rho):
    return np.clip(1 + (c - v) / ((1 + rho) * np.maximum(v, t)), 0, 2)


def envelope(s, q, t, rho, delta):
    # Centering is an orthogonal projection in RMS norm.
    # Each input p,y,q can change by at most delta in absolute units.
    v, c, w = s["v"], s["c"], s["w"]
    dp = 2 * np.sqrt(v) * delta + delta**2
    dc = (np.sqrt(v) + np.sqrt(w)) * delta + delta**2
    d = (1 + rho) * np.maximum(v, t)
    lower = (1 + rho) * np.maximum(v - dp, t)
    ds = np.minimum(2, (dc + dp) / lower + np.abs(c - v) * (1 + rho) * dp / (d * lower))
    a = slope(c, v, t, rho)
    return delta + 2 * np.abs(a) * delta + ds * (np.abs(q - s["mx"]) + 2 * delta)


def get_moments(y, p):
    y = y[:, ::2]
    p = p[:, ::2]
    allm = []
    for j in range(60):
        start = max(0, min(j - 7, 44))
        allm.append(moments(p[:, start : start + 16], y[:, start : start + 16]))
    return {k: np.stack([m[k] for m in allm], axis=1) for k in allm[0]}


def coverage(s, q, ref, t, rho, ppm, roi):
    delta = s["my"] * ppm * 1e-6
    D = envelope(s, q, t, rho, delta)
    relative = D / ref
    threshold = 1 - 10 ** (-0.1 / 1000)
    good = (ref > 0) & (relative <= threshold)
    # Exact witness: y -> y-delta, p -> p+delta, q -> q-delta.
    # Centered moments and slope unchanged; reference decreases by (1+2a)delta.
    witness = (1 + 2 * slope(s["c"], s["v"], t, rho)) * delta / ref
    fails = witness > threshold
    assert not np.any(good & fails)
    return {
        "coverage": float(good.mean()),
        "roi_coverage": float(good[..., roi].mean()),
        "witness_failure_fraction": float(fails.mean()),
        "roi_witness_failure_fraction": float(fails[..., roi].mean()),
        "relative_ppm_quantiles": (
            1e6 * np.quantile(relative, [0.1, 0.5, 0.9, 0.99, 1])
        ).tolist(),
    }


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
    p0, m = fit(x0, y0, tr, 0.001)
    p1 = predict(x1, m)
    y0 = y0.reshape(48, 120, -1).astype(float)
    y1 = y1.reshape(y0.shape).astype(float)
    p0 = p0.reshape(y0.shape)
    p1 = p1.reshape(y0.shape)
    rho = 1.0 if name == "frozen" else 10.0
    # Same validation and test windows as previous affine protocol.
    y0 = y0[28:]
    y1 = y1[28:]
    p0 = p0[28:]
    p1 = p1[28:]
    s = get_moments(y0, p0)
    q0 = p0[:, 1::2]
    q1 = p1[:, 1::2]
    off = y0[:, 1::2]
    on = y1[:, 1::2]
    base = od(on, off)
    scale = np.maximum(np.median(s["v"][:8], axis=(0, 1)), 1e-20)
    result = {
        "fit": name,
        "rho": rho,
        "train_rows": int(tr.sum()),
        "variance_quantiles": np.quantile(s["v"][8:], [0, 0.01, 0.5, 0.99, 1]).tolist(),
        "validation_median_variance_quantiles": np.quantile(
            scale, [0, 0.5, 1]
        ).tolist(),
        "old_fallback_count": int((s["v"][8:] <= 1e-20).sum()),
        "grid": [],
    }
    for factor in (0.0, 0.01, 0.1, 1.0, 10.0, 100.0):
        t = np.maximum(factor * scale, 1e-20)
        a = slope(s["c"], s["v"], t, rho)
        r0 = s["my"] + a * (q0 - s["mx"])
        r1 = s["my"] + a * (q1 - s["mx"])
        assert np.all(r0 > 0) and np.all(r1 > 0)
        sub = {k: v[8:] for k, v in s.items()}
        sv = {k: v[:8] for k, v in s.items()}
        row = {
            "factor": factor,
            "fraction_test_below_floor": float(np.mean(sub["v"] < t)),
            "validation_OFF": offscore(off[:8], r0[:8], roi),
            "test_OFF": offscore(off[8:], r0[8:], roi),
            "test_ON": stats(od(on[8:], r1[8:]), base[8:], roi),
            "validation_coverage_50ppm": coverage(sv, q0[:8], r0[:8], t, rho, 50, roi),
            "test_OFF_envelopes": {
                str(ppm): coverage(sub, q0[8:], r0[8:], t, rho, ppm, roi)
                for ppm in (10, 50, 100)
            },
            "test_ON_envelopes": {
                str(ppm): coverage(sub, q1[8:], r1[8:], t, rho, ppm, roi)
                for ppm in (10, 50, 100)
            },
        }
        result["grid"].append(row)
        print(
            name,
            factor,
            "OFF",
            row["test_OFF"]["rms_mOD"],
            "ON",
            row["test_ON"]["pooled_ratio"],
            "coverage50",
            row["test_ON_envelopes"]["50"]["coverage"],
            "ROI",
            row["test_ON_envelopes"]["50"]["roi_coverage"],
            flush=True,
        )
    # Illustrative fixed selection rule: maximize validation OFF coverage at
    # 50 ppm, subject to at most 1% increase over nominal validation OFF RMS.
    baseline = result["grid"][0]["validation_OFF"]["rms_mOD"]
    eligible = [
        r for r in result["grid"] if r["validation_OFF"]["rms_mOD"] <= 1.01 * baseline
    ]
    result["selected_factor"] = max(
        eligible,
        key=lambda r: (r["validation_coverage_50ppm"]["coverage"], -r["factor"]),
    )["factor"]
    dest = p / "variance-floor-result.json"
    d = json.loads(dest.read_text()) if dest.exists() else {}
    d[name] = result
    dest.write_text(json.dumps(d, indent=2) + "\n")
    print(
        "SUMMARY",
        result["variance_quantiles"],
        "fallback",
        result["old_fallback_count"],
        "selected",
        result["selected_factor"],
        flush=True,
    )


if __name__ == "__main__":
    run(Path(sys.argv[1]), sys.argv[2])
