"""Cross-fitted local affine calibration of fixed TS0036 linear references."""

import json
from pathlib import Path
import sys
import numpy as np
from eth_graphite_compare import fit, predict, od, rms, stats


def reduce_ir(a):
    return np.concatenate(
        [
            np.stack([b[:, j : j + 4].mean(1) for j in range(0, b.shape[1], 4)], axis=1)
            for b in (a[:, :62], a[:, 62:])
        ],
        axis=1,
    )


def calibrate(y, p, q, width, shrink):
    """For odd block targets q, use only neighboring even OFF anchors.
    Local slope ridge towards 1, normalized to local predictor variance.
    """
    assert y.shape == p.shape and q.shape == (len(y), 60, y.shape[-1])
    y = y[:, ::2]
    p = p[:, ::2]
    out = {
        k: np.empty_like(q, dtype=np.float64)
        for k in ("constant", "additive", "affine")
    }
    slopes = []
    for j in range(60):
        start = max(0, min(j - width // 2 + 1, 60 - width))
        xx = p[:, start : start + width]
        yy = y[:, start : start + width]
        mx = xx.mean(1)
        my = yy.mean(1)
        dx = xx - mx[:, None]
        dy = yy - my[:, None]
        var = np.mean(dx * dx, axis=1)
        cov = np.mean(dx * dy, axis=1)
        # Relative shrinkage; exact slope 1 for constant predictor.
        a = np.divide(
            cov + shrink * var,
            (1 + shrink) * var,
            out=np.ones_like(var),
            where=var > 1e-20,
        )
        a = np.clip(a, 0, 2)
        out["constant"][:, j] = my
        out["additive"][:, j] = my + q[:, j] - mx
        out["affine"][:, j] = my + a * (q[:, j] - mx)
        slopes.append(a)
    return out, np.stack(slopes, axis=1)


def offscore(y, ref, roi):
    if np.any(ref <= 0):
        return {"nonpositive": int(np.sum(ref <= 0))}
    d = od(y, ref)
    return {
        "rms_mOD": rms(d),
        "roi_rms_mOD": rms(d[..., roi]),
        "mean_bias_rms_mOD": rms(d.mean(1)),
        "within_chunk_std_mOD": rms(d.std(1)),
        "nonpositive": 0,
    }


def run(p, name):
    load = lambda k: np.load(p / (k + ".npy"), allow_pickle=False)
    y0, y1, nn = load("target0"), load("target1"), load("nn1")
    en = load("energy")
    roi = (en >= 41.5) & (en <= 42.5)
    x0 = np.c_[reduce_ir(load("IR0")), load("camera0")]
    x1 = np.c_[reduce_ir(load("IR1")), load("camera1")]
    c = np.repeat(np.arange(48), 120)
    j = np.tile(np.arange(120), 48)
    tr = (c < 28) if name == "frozen" else (j % 2 == 0) & ((c < 28) | (c >= 36))
    # For even-all variant, validation still excluded, all test targets odd held out.
    p0, m = fit(x0, y0, tr, 0.001)
    p1 = predict(x1, m)
    y0 = y0.reshape(48, 120, -1).astype(float)
    y1 = y1.reshape(y0.shape).astype(float)
    nn = nn.reshape(y0.shape)
    p0 = p0.reshape(y0.shape)
    p1 = p1.reshape(y0.shape)
    val = slice(28, 36)
    test = slice(36, 48)
    # Choose width and slope shrinkage solely on OFF validation odd blocks.
    candidates = []
    for w in (4, 8, 16, 32):
        for sh in (0.1, 1.0, 10.0):
            a, _ = calibrate(y0[val], p0[val], p0[val, 1::2], w, sh)
            sc = {k: offscore(y0[val, 1::2], r, roi) for k, r in a.items()}
            candidates.append({"width": w, "shrink": sh, "OFF": sc})
    choices = {}
    for k in ("constant", "additive", "affine"):
        choices[k] = min(
            (v for v in candidates if v["OFF"][k]["nonpositive"] == 0),
            key=lambda v: v["OFF"][k]["rms_mOD"],
        )
    results = {
        "fit": name,
        "train_rows": int(tr.sum()),
        "validation_grid": candidates,
        "selected": {
            k: {"width": v["width"], "shrink": v["shrink"], "val": v["OFF"][k]}
            for k, v in choices.items()
        },
        "OFF": {},
        "ON": {},
    }
    target = y0[test, 1::2]
    actual = y1[test, 1::2]
    base = od(actual, target)
    b_off = (y0[test, :-2:2] + y0[test, 2::2]) / 2
    results["OFF"]["bracket59"] = offscore(target[:, :-1], b_off, roi)
    results["OFF"]["frozen_direct"] = offscore(target, p0[test, 1::2], roi)
    results["ON"]["NN"] = stats(od(actual, nn[test, 1::2]), base, roi)
    results["ON"]["direct"] = stats(od(actual, p1[test, 1::2]), base, roi)
    results["ON"]["pair_anchor"] = stats(
        od(actual, target + p1[test, 1::2] - p0[test, 1::2]), base, roi
    )
    for k, v in choices.items():
        w = v["width"]
        sh = v["shrink"]
        rr, s = calibrate(y0[test], p0[test], p0[test, 1::2], w, sh)
        r_on, s1 = calibrate(y0[test], p0[test], p1[test, 1::2], w, sh)
        results["OFF"][k] = offscore(target, rr[k], roi)
        results["OFF"][k]["matched59"] = offscore(target[:, :-1], rr[k][:, :-1], roi)
        results["ON"][k] = stats(od(actual, r_on[k]), base, roi)
        if k == "affine":
            results["slope_quantiles"] = np.quantile(
                s, [0, 0.01, 0.5, 0.99, 1]
            ).tolist()
            results["slope_clipped_fraction"] = float(np.mean((s == 0) | (s == 2)))
    # Controlled same anchor comparison at affine-selected width and shrink.
    v = choices["affine"]
    w = v["width"]
    sh = v["shrink"]
    r, s = calibrate(y0[test], p0[test], p0[test, 1::2], w, sh)
    r_on, _ = calibrate(y0[test], p0[test], p1[test, 1::2], w, sh)
    results["matched_anchors"] = {
        "width": w,
        "shrink": sh,
        "OFF": {k: offscore(target, a, roi) for k, a in r.items()},
        "ON": {k: stats(od(actual, a), base, roi) for k, a in r_on.items()},
    }
    for k, v in results["OFF"].items():
        print(name, "OFF", k, v, flush=True)
    for k, v in results["ON"].items():
        print(
            name,
            "ON",
            k,
            v["pooled_ratio"],
            v["roi_ratio"],
            v["relative_map_change"],
            flush=True,
        )
    print(
        "CHOICES", results["selected"], "SLOPES", results["slope_quantiles"], flush=True
    )
    dest = p / "affine-result.json"
    d = json.loads(dest.read_text()) if dest.exists() else {}
    d[name] = results
    dest.write_text(json.dumps(d, indent=2) + "\n")


if __name__ == "__main__":
    run(Path(sys.argv[1]), sys.argv[2])
