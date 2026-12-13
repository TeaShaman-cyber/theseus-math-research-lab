"""Fixed-model perturbations in pooled witness count units."""

import json
from pathlib import Path
import sys
import numpy as np
from eth_graphite_compare import fit, rms, od
from eth_local_affine import reduce_ir
from eth_quadratic import residual_features
from eth_variance_floor import get_moments, slope


def product_bound(z, h):
    i, j = np.triu_indices(z.shape[1])
    return np.abs(z[:, i]) * h[:, j] + np.abs(z[:, j]) * h[:, i] + h[:, i] * h[:, j]


def reference(s, q, t, rho):
    return s["my"] + slope(s["c"], s["v"], t, rho) * (q - s["mx"])


def reference_envelope(s, q, t, rho, da, dq):
    v, c, w = s["v"], s["c"], s["w"]
    dv = 2 * np.sqrt(v) * da + da**2
    dc = np.sqrt(w) * da
    d = (1 + rho) * np.maximum(v, t)
    lower = (1 + rho) * np.maximum(v - dv, t)
    ds = np.minimum(2, (dc + dv) / lower + np.abs(c - v) * (1 + rho) * dv / (d * lower))
    a = slope(c, v, t, rho)
    return np.abs(a) * (da + dq) + ds * (np.abs(q - s["mx"]) + da + dq)


def window_max(a):
    a = a[:, ::2]
    return np.stack(
        [
            a[:, max(0, min(j - 7, 44)) : max(0, min(j - 7, 44)) + 16].max(1)
            for j in range(60)
        ],
        axis=1,
    )


def model_fit(x, y, tr, k, lam):
    p, m = fit(x, y, tr, 0.001)
    mu, sd, keep, _, _ = m
    z = (x[:, keep] - mu) / sd
    _, u = np.linalg.eigh(z[tr].T @ z[tr] / tr.sum())
    u = u[:, -16:][:, ::-1][:, :k]
    q = residual_features(z @ u, k)
    qm = q[tr].mean(0)
    qs = q[tr].std(0)
    active = qs > 1e-12
    t = (q[:, active] - qm[active]) / qs[active]
    T = t[tr]
    C = np.linalg.solve(
        T.T @ T / len(T) + lam * np.eye(len(T.T)), T.T @ (y - p)[tr] / len(T)
    )
    return m, (u, qm[active], qs[active], active, C)


def prediction(x, m, quad):
    mu, sd, keep, B, ym = m
    z = (x[:, keep] - mu) / sd
    p = z @ B + ym
    if quad is not None:
        u, qm, qs, active, C = quad
        p += ((residual_features(z @ u, u.shape[1])[:, active] - qm) / qs) @ C
    return p


def pred_bound(x, h, m, quad):
    mu, sd, keep, B, _ = m
    z = (x[:, keep] - mu) / sd
    H = np.broadcast_to(h, x.shape)[:, keep] / sd
    b = H @ np.abs(B)
    if quad is not None:
        u, _, qs, active, C = quad
        b += (product_bound(z @ u, H @ np.abs(u))[:, active] / qs) @ np.abs(C)
    return b


def metrics(r, R, roi):
    if np.any(R <= 0):
        return {"nonpositive": int((R <= 0).sum())}
    e = 1000 * np.log10(R / r)
    return {
        "rms_mOD": rms(e),
        "roi_rms_mOD": rms(e[..., roi]),
        "max_abs_mOD": float(np.abs(e).max()),
        "roi_max_abs_mOD": float(np.abs(e[..., roi]).max()),
        "fraction_within_0p1": float((np.abs(e) <= 0.1).mean()),
        "roi_fraction_within_0p1": float((np.abs(e[..., roi]) <= 0.1).mean()),
    }


def run(p, name, only):
    load = lambda k: np.load(p / (k + ".npy"), allow_pickle=False)
    y0 = load("target0")
    en = load("energy")
    roi = (en >= 41.5) & (en <= 42.5)
    x0 = np.c_[reduce_ir(load("IR0")), load("camera0")]
    x1 = np.c_[reduce_ir(load("IR1")), load("camera1")]
    c = np.repeat(np.arange(48), 120)
    j = np.tile(np.arange(120), 48)
    tr = (c < 28) if name == "frozen" else (j % 2 == 0) & ((c < 28) | (c >= 36))
    root = Path(__file__).parent
    old = json.loads((root / "eth-quadratic-result.json").read_text())[name]
    sel = old["selected"]
    m, quad = model_fit(x0, y0, tr, sel["k"], sel["lambda"])
    rho = 1.0 if name == "frozen" else 10.0
    factor = json.loads((root / "eth-variance-floor-result.json").read_text())[name][
        "selected_factor"
    ]
    shape = (12, 120, y0.shape[1])
    scale = np.median(
        get_moments(
            y0.reshape(48, 120, -1)[28:36].astype(float),
            prediction(x0[3360:4320], m, None).reshape(8, 120, -1),
        )["v"],
        axis=(0, 1),
    )
    # Identical linear-derived floor for both model classes, no re-selection.
    X = x0[4320:].astype(float)
    Q = x1[4320:].astype(float)
    Y = y0[4320:].reshape(shape).astype(float)
    result = {
        "fit": name,
        "rho": rho,
        "factor": factor,
        "quadratic_selection": sel,
        "models": {},
    }
    groups = {
        "IR": np.r_[np.ones(211), np.zeros(153)],
        "camera": np.r_[np.zeros(211), np.ones(153)],
        "both": np.ones(364),
    }
    for label, qmodel in (("linear", None), ("quadratic", quad)):
        if label != only:
            continue
        P = prediction(X, m, qmodel).reshape(shape)
        q = prediction(Q, m, qmodel).reshape(shape)[:, 1::2]
        s = get_moments(Y, P)
        result["models"][label] = {}
        for f in (0.0, factor):
            t = np.maximum(f * scale, 1e-20)
            r = reference(s, q, t, rho)
            assert np.all(r > 0)
            row = {
                "nominal_OFF_rms_mOD": rms(
                    od(Y[:, 1::2], reference(s, P[:, 1::2], t, rho))
                ),
                "scenarios": {},
            }
            for g, mask in groups.items():
                h = 0.5 * mask
                b0 = pred_bound(X, h, m, qmodel).reshape(shape)
                b1 = pred_bound(Q, h, m, qmodel).reshape(shape)[:, 1::2]
                D = reference_envelope(s, q, t, rho, window_max(b0), b1)
                eta = 1 - 10 ** (-0.1 / 1000)
                cov = D / r <= eta
                case = {
                    "box_coverage": float(cov.mean()),
                    "roi_box_coverage": float(cov[..., roi].mean()),
                    "median_prediction_bound": float(np.median(b1)),
                    "median_reference_bound": float(np.median(D)),
                }
                for kind in ("offset_common", "offset_ON", "gain_common", "gain_ON"):
                    A = X.copy()
                    B = Q.copy()
                    if kind == "offset_common":
                        A += h
                        B += h
                    if kind == "offset_ON":
                        B += h
                    if kind == "gain_common":
                        A *= 1 + 0.001 * mask
                        B *= 1 + 0.001 * mask
                    if kind == "gain_ON":
                        B *= 1 + 0.001 * mask
                    pp = prediction(A, m, qmodel).reshape(shape)
                    qq = prediction(B, m, qmodel).reshape(shape)[:, 1::2]
                    R = reference(get_moments(Y, pp), qq, t, rho)
                    if kind.startswith("offset"):
                        assert np.all(np.abs(R - r) <= D + 1e-12)
                    case[kind] = metrics(r, R, roi)
                row["scenarios"][g] = case
            result["models"][label][str(f)] = row
            b = row["scenarios"]["both"]
            print(
                name,
                label,
                f,
                "OFF",
                row["nominal_OFF_rms_mOD"],
                "box",
                b["box_coverage"],
                "ROI",
                b["roi_box_coverage"],
                "offset common",
                b["offset_common"]["rms_mOD"],
                "ON",
                b["offset_ON"]["rms_mOD"],
                "gain common",
                b["gain_common"]["rms_mOD"],
                "gain ON",
                b["gain_ON"]["rms_mOD"],
                flush=True,
            )
    dest = p / "witness-budget-result.json"
    d = json.loads(dest.read_text()) if dest.exists() else {}
    if name in d:
        d[name]["models"].update(result["models"])
    else:
        d[name] = result
    dest.write_text(json.dumps(d, indent=2) + "\n")


if __name__ == "__main__":
    run(Path(sys.argv[1]), sys.argv[2], sys.argv[3])
