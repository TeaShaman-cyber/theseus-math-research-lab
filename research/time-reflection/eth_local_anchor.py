"""Fair paired local baseline on held-out OFF blocks; uses frozen validation choices."""

import json
from pathlib import Path
import sys
import numpy as np
from eth_linear_pilot import rms


def compare(x, y, g, choice):
    chunk, block, state = g.T
    train = (state == 0) & (chunk < 24)
    test = (state == 0) & (chunk >= 31)
    mu = x[train].mean(0)
    sd = x[train].std(0)
    active = sd > 0
    z = (x[:, active] - mu[active]) / sd[active]
    ym = y[train].mean(0)
    t = z[train]
    target = y[train] - ym
    R = t.T @ t / len(t)
    S = t.T @ target / len(t)
    eig, U = np.linalg.eigh(R)
    eig = np.maximum(eig, 0.0)
    A = U.T @ S
    out = {}
    for family, entry in choice.items():
        param = entry["param"]
        if family == "ridge":
            B = U @ (A / (eig[:, None] + param))
        else:
            good = np.flatnonzero(eig > max(eig[-1] * 1e-12, 1e-14))[
                -min(param, len(eig)) :
            ]
            B = U[:, good] @ (A[good] / eig[good, None])
        yp = z[test] @ B + ym
        yt = y[test]
        gt = g[test]
        assert np.isclose(rms(yt - yp), entry["test"]["rms"], rtol=1e-12)
        # Each even OFF block anchors its immediate following odd OFF block.
        # Both predictors get exactly the same measured anchor; no use of odd targets.
        assert np.array_equal(gt[::2, 0], gt[1::2, 0])
        assert np.array_equal(gt[::2, 1] + 1, gt[1::2, 1])
        anchor = yt[::2]
        truth = yt[1::2]
        direct = truth - anchor
        corrected = truth - (yp[1::2] + anchor - yp[::2])
        frozen = truth - yp[1::2]
        per = []
        for c in np.unique(gt[:, 0]):
            mask = gt[1::2, 0] == c
            per.append(rms(corrected[mask]) / rms(direct[mask]))
        out[family] = {
            "paired_count": len(truth),
            "classical_previous_OFF_rms": rms(direct),
            "frozen_rms": rms(frozen),
            "anchored_rms": rms(corrected),
            "anchored_ratio": rms(corrected) / rms(direct),
            "per_chunk_ratio": per,
        }
    return out


if __name__ == "__main__":
    p = Path(sys.argv[1])
    selected = sys.argv[2:]
    base = json.loads((p / "eth-linear-result.json").read_text())
    with np.load(p / "block_features.npz", allow_pickle=False) as f:
        g = f["g"]
        y = f["XUV_spectra"]
        ir = f["IR_spectra"]
        cam = f["CAMERA_images"]
        edge = f["XUV_edge_spectra"]
    combos = {"camera": cam, "external": np.c_[ir, cam], "all": np.c_[ir, cam, edge]}
    dest = p / "eth-anchor-result.json"
    r = json.loads(dest.read_text()) if dest.exists() else {}
    for name in selected:
        r[name] = compare(combos[name], y, g, base["models"][name])
        print(
            name,
            [
                (k, v["anchored_ratio"], v["per_chunk_ratio"])
                for k, v in r[name].items()
            ],
            flush=True,
        )
        dest.write_text(json.dumps(r, indent=2) + "\n")
