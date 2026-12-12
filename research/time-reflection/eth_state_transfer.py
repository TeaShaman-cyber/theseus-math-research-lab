"""Pump-state diagnostics and paired OFF negative controls, ETH TS0012."""

import json
from pathlib import Path
import sys
import numpy as np
from eth_linear_pilot import mapped_npz, rms, features


def state_shift(x, g):
    c, b, s = g.T
    tr = (c < 24) & (s == 0)
    mu = x[tr].mean(0)
    sd = x[tr].std(0)
    use = sd > 0
    z = (x[:, use] - mu[use]) / sd[use]
    pair = z[1::2] - z[::2]
    cg = g[::2, 0]
    # Fit a direction on training paired differences, test sign only.
    v = pair[cg < 24].mean(0)
    tt = pair[cg >= 31]
    neg = z[(c >= 31) & (s == 0)].reshape(10, 80, -1)
    offdiff = (neg[:, 1::2] - neg[:, ::2]).reshape(-1, neg.shape[-1])
    per = [float(np.mean(pair[cg == j] @ v > 0)) for j in range(31, 41)]
    return dict(
        n_features=int(use.sum()),
        mean_shift_rms=rms(tt.mean(0)),
        paired_shift_rms=rms(tt),
        off_adjacent_rms=rms(offdiff),
        direction_sign_fraction=float(np.mean(tt @ v > 0)),
        per_chunk_sign_fraction=per,
    )


def prediction(x, y, g, lam):
    c, b, s = g.T
    tr = (c < 24) & (s == 0)
    mu = x[tr].mean(0)
    sd = x[tr].std(0)
    a = sd > 0
    z = (x[:, a] - mu[a]) / sd[a]
    ym = y[tr].mean(0)
    t = z[tr]
    R = t.T @ t / len(t)
    S = t.T @ (y[tr] - ym) / len(t)
    B = np.linalg.solve(R + lam * np.eye(len(R)), S)
    return z @ B + ym


def contrast(y, ref):
    assert (y > 0).all() and (ref > 0).all()
    return -1000 * np.log10(y / ref)


def evaluate(y, p, g, en):
    c, b, s = g.T
    off = y[(c >= 31) & (s == 0)].reshape(10, 80, -1)
    on = y[(c >= 31) & (s == 1)].reshape(10, 80, -1)
    po = p[(c >= 31) & (s == 0)].reshape(off.shape)
    pn = p[(c >= 31) & (s == 1)].reshape(on.shape)
    # ON block j is bracketed by OFF j-1 and j. Equal weighting is a
    # stored-block approximation, not an assertion of precise time spacing.
    base = (off[:, :-1] + off[:, 1:]) / 2
    new = base + pn[:, 1:] - (po[:, :-1] + po[:, 1:]) / 2
    raw = contrast(on[:, 1:], base)
    cor = contrast(on[:, 1:], new)
    # OFF j is bracketed by OFF j-1 and j+1. No target reuse in the anchor.
    target = off[:, 1:-1:2]
    b0 = (off[:, :-2:2] + off[:, 2::2]) / 2
    b1 = b0 + po[:, 1:-1:2] - (po[:, :-2:2] + po[:, 2::2]) / 2
    d0 = contrast(target, b0)
    d1 = contrast(target, b1)
    roi = (en >= 41.5) & (en <= 42.5)
    # Descriptive map means by acquisition chunk, no interpretation of delay.
    avg0 = raw.mean(1)
    avg1 = cor.mean(1)
    # Synthetic target-only log-domain injection; reference is frozen.
    injected = on[:, 1:] * 10 ** (-0.001)
    assert np.max(np.abs(contrast(injected, new) - cor - 1)) < 1e-10
    return dict(
        off_negative_control={
            "pairs": int(np.prod(target.shape[:2])),
            "raw_mOD_rms": rms(d0),
            "corrected_mOD_rms": rms(d1),
            "ratio": rms(d1) / rms(d0),
            "roi_ratio": rms(d1[..., roi]) / rms(d0[..., roi]),
            "per_chunk_ratios": [rms(a) / rms(b) for a, b in zip(d1, d0)],
        },
        on_descriptive={
            "pairs": int(np.prod(raw.shape[:2])),
            "raw_map_rms_mOD": rms(avg0),
            "corrected_map_rms_mOD": rms(avg1),
            "map_change_rms_mOD": rms(avg1 - avg0),
            "relative_map_change": rms(avg1 - avg0) / rms(avg0),
            "roi_raw_chunk_means_mOD": avg0[:, roi].mean(1).tolist(),
            "roi_corrected_chunk_means_mOD": avg1[:, roi].mean(1).tolist(),
            "reference_min": float(new.min()),
        },
    )


def main(p, selected):
    with np.load(p / "block_features.npz", allow_pickle=False) as f:
        g = f["g"]
        y = f["XUV_spectra"]
        ir = f["IR_spectra"]
        cam = f["CAMERA_images"]
        edge = f["XUV_edge_spectra"]
    en = mapped_npz(p / "TS0012.npz", "XUV_energy_eV")
    choices = {"camera": 0.001, "external": 0.01, "all": 0.01}
    combos = {
        "SHG": ir[:, :61],
        "NIR": ir[:, 61:],
        "IR": ir,
        "camera": cam,
        "edge": edge,
        "external": np.c_[ir, cam],
        "all": np.c_[ir, cam, edge],
    }
    dest = p / "eth-state-result.json"
    result = (
        json.loads(dest.read_text()) if dest.exists() else {"shift": {}, "models": {}}
    )
    for name in selected:
        x = combos[name]
        result["shift"][name] = state_shift(x, g)
        if name in choices:
            pr = prediction(x, y, g, choices[name])
            result["models"][name] = evaluate(y, pr, g, en)
        print(name, result["shift"][name], result["models"].get(name), flush=True)
        dest.write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main(Path(sys.argv[1]), sys.argv[2:])
