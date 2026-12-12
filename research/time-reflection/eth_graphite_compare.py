"""Matched archived NN/linear reference comparison on TS0036 block means."""

import json
from pathlib import Path
import sys
import numpy as np


def rms(a):
    return float(np.sqrt(np.mean(a * a)))


def fit(x, y, tr, lam):
    mu = x[tr].mean(0, dtype=np.float64)
    sd = x[tr].std(0, dtype=np.float64)
    keep = sd > 0
    z = (x[:, keep].astype(float) - mu[keep]) / sd[keep]
    ym = y[tr].mean(0, dtype=np.float64)
    t = z[tr]
    R = t.T @ t / len(t)
    S = t.T @ (y[tr] - ym) / len(t)
    B = np.linalg.solve(R + lam * np.eye(len(R)), S)
    return z @ B + ym, (mu[keep], sd[keep], keep, B, ym)


def predict(x, model):
    mu, sd, keep, B, ym = model
    return ((x[:, keep] - mu) / sd) @ B + ym


def od(y, ref):
    assert (y > 0).all() and (ref > 0).all()
    return -1000 * np.log10(y.astype(float) / ref)


def stats(v, base, roi):
    s = v.std(1)
    b = base.std(1)
    return dict(
        pooled_std_mOD=rms(s),
        pooled_ratio=rms(s) / rms(b),
        roi_ratio=rms(s[:, roi]) / rms(b[:, roi]),
        energy_mean_std_ratio=float(np.mean(s) / np.mean(b)),
        rms_energy_mean_std_ratio=rms(s.mean(0)) / rms(b.mean(0)),
        improved_chunks=int(np.sum(np.mean(s * s, axis=1) < np.mean(b * b, axis=1))),
        improved_pixels=int(np.sum(np.mean(s, axis=0) < np.mean(b, axis=0))),
        mean_map_rms_mOD=rms(v.mean(1)),
        mean_map_change_mOD=rms(v.mean(1) - base.mean(1)),
        relative_map_change=rms(v.mean(1) - base.mean(1)) / rms(base.mean(1)),
    )


def run(p, name):
    load = lambda k: np.load(p / (k + ".npy"), allow_pickle=False)
    y0, y1, nn = load("target0"), load("target1"), load("nn1")
    en = load("energy")
    roi = (en >= 41.5) & (en <= 42.5)
    assert roi.sum() == 14
    if name == "camera":
        x0, x1 = load("camera0"), load("camera1")
    else:
        assert name == "external_pooled"

        def reduce_ir(a):
            # Keep two separated wavelength bands separate; bins of <=4 adjacent pixels.
            return np.concatenate(
                [
                    np.stack(
                        [b[:, j : j + 4].mean(1) for j in range(0, b.shape[1], 4)],
                        axis=1,
                    )
                    for b in (a[:, :62], a[:, 62:])
                ],
                axis=1,
            )

        x0 = np.c_[reduce_ir(load("IR0")), load("camera0")]
        x1 = np.c_[reduce_ir(load("IR1")), load("camera1")]
    c = np.repeat(np.arange(48), 120)
    tr = c < 28
    val = (c >= 28) & (c < 36)
    test = c >= 36
    # Validation criterion: actual OFF reference intensity RMSE, never ON labels.
    candidates = {}
    for lam in (0.001, 0.01, 0.1, 1.0):
        p0, _ = fit(x0, y0, tr, lam)
        candidates[str(lam)] = rms(y0[val] - p0[val])
    lam = float(min(candidates, key=candidates.get))
    p0, m = fit(x0, y0, tr, lam)
    p1 = predict(x1, m)
    # Same reference information as baseline, adjacent OFF block; no ON targets in correction.
    anchored = y0 + p1 - p0
    # All-OFF fit, as a second descriptive comparison; not an independent test.
    pa0, ma = fit(x0, y0, np.ones(len(y0), bool), lam)
    pa1 = predict(x1, ma)
    aa = y0 + pa1 - pa0
    base = od(y1, y0).reshape(48, 120, -1)
    result = {
        "lambda": lam,
        "validation": candidates,
        "rows": {
            "train": int(tr.sum()),
            "validation": int(val.sum()),
            "test": int(test.sum()),
        },
        "off_test": {},
        "ON": {},
    }
    t = y0[test].reshape(12, 120, -1)
    q = p0[test].reshape(t.shape)
    ref = (t[:, :-2:2] + t[:, 2::2]) / 2
    new = ref + q[:, 1:-1:2] - (q[:, :-2:2] + q[:, 2::2]) / 2
    d = od(t[:, 1:-1:2], ref)
    d1 = od(t[:, 1:-1:2], new)
    result["off_test"] = {
        "count": 12 * 59,
        "raw_mOD_rms": rms(d),
        "corrected_mOD_rms": rms(d1),
        "ratio": rms(d1) / rms(d),
        "roi_ratio": rms(d1[..., roi]) / rms(d[..., roi]),
        "absolute_prediction_rms": rms(y0[test] - p0[test]),
    }
    for k, ref in {
        "NN": nn,
        "frozen": p1,
        "frozen_anchor": anchored,
        "all_OFF": pa1,
        "all_OFF_anchor": aa,
    }.items():
        bad = int(np.sum(ref <= 0))
        v = {"nonpositive_block_pixels": bad, "min_reference": float(ref.min())}
        if not bad:
            z = od(y1, ref).reshape(48, 120, -1)
            v["all"] = stats(z, base, roi)
            v["heldout_chunks"] = stats(z[36:], base[36:], roi)
        result["ON"][k] = v
        print(name, k, v, flush=True)
    result["baseline"] = {
        "all_mOD_std": rms(base.std(1)),
        "heldout_mOD_std": rms(base[36:].std(1)),
    }
    dest = p / "compare36.json"
    r = json.loads(dest.read_text()) if dest.exists() else {}
    r[name] = result
    dest.write_text(json.dumps(r, indent=2) + "\n")
    print("OFF_CONTROL", name, result["off_test"], "LAMBDA", lam, flush=True)


if __name__ == "__main__":
    run(Path(sys.argv[1]), sys.argv[2])
