"""Frozen transfer of LiF witness maps to the independent polarization acquisition."""

import hashlib
import json
from pathlib import Path
import sys
import h5py
import numpy as np

REF = np.arange(200, 900)
TARGET = np.arange(1000, 1130)
IDX = np.r_[REF, TARGET]
NREF = len(REF)
CAP = 0.5
RANK = 4


def load(path):
    with h5py.File(path) as h:
        a = h["data/res0/on"][...][..., IDX]
        b = h["data/res0/off"][...][..., IDX]
        x = a.astype(float) - h["data/bg0/on"][...].mean(0)[IDX]
        y = b.astype(float) - h["data/bg0/off"][...].mean(0)[IDX]
    valid_on = ((a != 65535) & (x > 0)).all(axis=-1)
    valid_off = ((b != 65535) & (y > 0)).all(axis=-1)
    return x, y, valid_on, valid_off


def pairs(y, valid):
    n = y.shape[-2] // 2 * 2
    mask = valid[..., :n:2] & valid[..., 1:n:2]
    a = y[..., :n:2, :][mask]
    b = y[..., 1:n:2, :][mask]
    return -np.log10(a / b), int(mask.size)


def rms(x):
    return float(np.sqrt(np.mean(x * x)))


def ratio(a, b):
    v = rms(b)
    return rms(a) / v if v else None


def train(p):
    rows = []
    for i in range(2):
        _, y, _, valid = load(p / f"train{i}.h5")
        d, n = pairs(y, valid)
        assert len(d) == n == 1120
        rows.append(d)
    d = np.concatenate(rows)
    X, Y = d[:, :NREF], d[:, NREF:]
    u, s, vt = np.linalg.svd(X, full_matrices=False)
    B = (vt[:RANK].T / s[:RANK]) @ (u[:, :RANK].T @ Y)
    l, sv, r = np.linalg.svd(B, full_matrices=False)
    C = (l * np.minimum(sv, CAP)) @ r
    assert np.isclose(sv[0], 0.8067975483603153, rtol=1e-10)
    assert np.linalg.norm(C, 2) <= CAP + 1e-12
    np.savez(p / "frozen.npz", B=B, C=C)
    print(
        "FROZEN",
        float(sv[0]),
        np.linalg.norm(C, 2),
        hashlib.sha256((p / "frozen.npz").read_bytes()).hexdigest(),
    )


def run(p):
    with np.load(p / "frozen.npz", allow_pickle=False) as f:
        maps = {"raw": np.zeros_like(f["C"]), "rank4": f["B"], "cap": f["C"]}
    assert np.linalg.norm(maps["cap"], 2) <= CAP + 1e-12
    rows = []
    contrasts = {k: [] for k in maps}
    reference = []
    a, b = np.polyfit(
        [577, 635, 655, 666, 1035.5, 1119, 1137.5],
        [27.2, 26.31, 25.99, 25.85, 20.7, 19.5, 19.2],
        1,
    )
    en = 1239.843 / (a * TARGET + b)
    time = -(np.arange(100) * 0.1 + 3 - 11.1) * 6.6
    near = np.abs(time) <= 5
    bands = [(59, 60), (60, 61), (61, 62), (62, 63), (63, 64)]
    for path in sorted(p.glob("pol*.h5")):
        x, y, vx, vy = load(path)
        assert x.ndim == 4 and x.shape[:2] == (100, 2)
        row = {"file": path.name, "shape": list(x.shape), "states": []}
        valid = vx & vy
        n = valid.sum(-1)
        # Entire fixed spectral band must be valid; no test-dependent pixel selection.
        assert (n > 0).all(), (
            "unobservable delay/polarization under fixed validity contract"
        )
        xm = np.where(valid[..., None], x, 0).sum(-2) / n[..., None]
        ym = np.where(valid[..., None], y, 0).sum(-2) / n[..., None]
        d = -np.log10(xm / ym)
        # Source polarization script heat baseline 30:40, no highpass or fitted line shape.
        d = d - d[30:40].mean(0)
        reference.append(d[:, :, :NREF])
        for j in range(2):
            z, possible = pairs(y[:, j], vy[:, j])
            t = z[:, NREF:]
            state = {
                "angle_index": j,
                "pairs": len(z),
                "possible": possible,
                "pump_valid": int(valid[:, j].sum()),
                "pump_possible": int(valid[:, j].size),
                "raw_noise_mOD": 1000 * rms(t),
                "noise": {},
            }
            for k, M in maps.items():
                state["noise"][k] = ratio(t - z[:, :NREF] @ M, t)
            row["states"].append(state)
        for k, M in maps.items():
            contrasts[k].append(d[:, :, NREF:] - d[:, :, :NREF] @ M)
        rows.append(row)
        print(
            path.name, [(s["pairs"], s["possible"], s["noise"]) for s in row["states"]]
        )
    assert len(rows) == 9
    raw = np.array(contrasts["raw"])
    report = {
        "frozen_sha256": hashlib.sha256((p / "frozen.npz").read_bytes()).hexdigest(),
        "rows": rows,
        "methods": {},
    }
    # Independent acquisition scan-to-scan dispersion and odd/even scan group differences.
    for k, values in contrasts.items():
        v = np.array(values)
        mean = v.mean(0)
        polarization = mean[:, 1] - mean[:, 0]
        rawpol = raw.mean(0)[:, 1] - raw.mean(0)[:, 0]
        bandmeans = [
            1000 * float(polarization[near][:, (en >= lo) & (en < hi)].mean())
            for lo, hi in bands
        ]
        report["methods"][k] = {
            "scan_dispersion_ratio": ratio(v - v.mean(0), raw - raw.mean(0)),
            "odd_even_ratio": ratio(
                v[::2].mean(0) - v[1::2].mean(0), raw[::2].mean(0) - raw[1::2].mean(0)
            ),
            "polarization_change_ratio": ratio(
                polarization[near] - rawpol[near], rawpol[near]
            ),
            "polarization_band_means_mOD": bandmeans,
            "mean_polarization_near_mOD": 1000 * rms(polarization[near]),
            "mean_pump_change_ratio": ratio(mean - raw.mean(0), raw.mean(0)),
        }
        print(k, report["methods"][k])
    ref = np.array(reference).mean(0)
    report["observed_reference_target_norm_ratio"] = float(
        np.linalg.norm(ref) / np.linalg.norm(raw.mean(0))
    )
    states = [state for row in rows for state in row["states"]]
    weights = np.array([s["raw_noise_mOD"] ** 2 * s["pairs"] for s in states])
    report["validity"] = {
        "pump_valid": sum(s["pump_valid"] for s in states),
        "pump_possible": sum(s["pump_possible"] for s in states),
        "noise_pairs": sum(s["pairs"] for s in states),
        "noise_possible": sum(s["possible"] for s in states),
    }
    for k, M in maps.items():
        ratios = np.array([s["noise"][k] for s in states])
        entry = report["methods"][k]
        entry["pooled_noise_ratio"] = float(
            np.sqrt(np.dot(weights, ratios**2) / weights.sum())
        )
        entry["noise_ratio_range"] = [float(ratios.min()), float(ratios.max())]
        entry["band_directional_gains"] = []
        for lo, hi in bands:
            w = ((en >= lo) & (en < hi)).astype(float)
            w /= w.sum()
            gain = float(np.linalg.norm(M @ w) / np.linalg.norm(w))
            assert gain <= np.linalg.norm(M, 2) + 1e-12
            entry["band_directional_gains"].append(gain)
    # Observed ratio includes nuisance, cannot establish physical signal leakage.
    (p / "polarization-result.json").write_text(json.dumps(report, indent=2) + "\n")
    print("POL_TRANSFER_COMPLETE")


if __name__ == "__main__":
    p = Path(sys.argv[1])
    if sys.argv[2] == "train":
        train(p)
    elif sys.argv[2] == "test":
        run(p)
    else:
        raise ValueError("train or test required")
