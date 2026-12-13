"""Exploratory order-domain diagnostic, not physical-time noise calibration."""

import json
from pathlib import Path
import sys
import numpy as np
from eth_linear_pilot import mapped_npz


def second_moment(x, h):
    if not 0 < h or 2 * h >= x.shape[-1]:
        raise ValueError("lag must fit inside window")
    d = x[..., 2 * h :] - 2 * x[..., h:-h] + x[..., : -2 * h]
    return float(np.mean(d * d))


def fit_rw_white(v1, v2):
    return (v2 - v1) / 2, (2 * v1 - v2) / 6


def predict_second(q, B, h):
    return 2 * q * h + 6 * B


def diagnostic(train, test, lags):
    q, B = fit_rw_white(second_moment(train, 1), second_moment(train, 2))
    rows = []
    for h in lags:
        tr = second_moment(train, h)
        te = second_moment(test, h)
        pred = predict_second(q, B, h)
        # First differences supply an independent population identity.
        first = float(np.mean((test[..., h:] - test[..., :-h]) ** 2))
        rows.append(
            {
                "lag": h,
                "train_second": tr,
                "test_second": te,
                "pred_second": pred,
                "test_over_pred": te / pred if pred > 0 else None,
                "test_first": first,
                "pred_first": q * h + 2 * B,
            }
        )
    # Chunks are the grouping unit, not assumed independent replicates.
    return {"q": q, "B": B, "admissible": bool(q >= 0 and B >= 0), "lags": rows}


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
    signals = {k: [] for k in ("XUV", "XUV_ROI", "SHG", "NIR", "camera", "edge")}
    for j in range(41):
        u = x[ii[j]]
        v = ir[ii[j]]
        signals["XUV"].append(u.mean(-1))
        signals["XUV_ROI"].append(u[..., roi].mean(-1))
        signals["SHG"].append(v[..., :61].mean(-1))
        signals["NIR"].append(v[..., 61:].mean(-1))
        signals["camera"].append(cam[ii[j]].mean((-1, -2)))
        signals["edge"].append(edge[ii[j]].mean(-1))
    out = {
        "dataset": "TS0012",
        "scope": "archive order only",
        "roi_bins": int(roi.sum()),
        "train_chunks": [0, 23],
        "validation_unused": [24, 30],
        "test_chunks": [31, 40],
        "off_rows": len(off),
        "channels": {},
    }
    for name, signal in signals.items():
        a = np.asarray(signal)
        assert np.isfinite(a).all() and a.shape == (41, 80, 10)
        # Fixed phase template estimated on early windows only.
        demeaned = a - a.mean(-1, keepdims=True)
        phase = demeaned[:24].mean((0, 1))
        corrected = a - phase
        out["channels"][name] = {
            "position_diagnostic": {
                "training_template": phase.tolist(),
                "train_fraction_within_block_energy": float(
                    np.mean(phase**2) / np.mean(demeaned[:24] ** 2)
                ),
                "test_fraction_within_block_energy_removed": float(
                    1
                    - np.mean((demeaned[31:] - phase) ** 2)
                    / np.mean(demeaned[31:] ** 2)
                ),
                "phase_removed_exposure": diagnostic(
                    corrected[:24], corrected[31:], (1, 2, 3, 4)
                ),
            }
        }
        for level, data, lags in (
            ("exposure", a, (1, 2, 3, 4)),
            ("block_mean", a.mean(-1), (1, 2, 4, 8, 16)),
        ):
            r = diagnostic(data[:24], data[31:], lags)
            # Held-out per-chunk ratios at each lag, retaining heterogeneity.
            for row in r["lags"]:
                pred = row["pred_second"]
                ratios = (
                    [
                        second_moment(data[j : j + 1], row["lag"]) / pred
                        for j in range(31, 41)
                    ]
                    if pred > 0
                    else []
                )
                row["test_chunk_ratio_range"] = (
                    [min(ratios), max(ratios)] if ratios else None
                )
            out["channels"][name][level] = r
            print(
                name,
                level,
                "q",
                r["q"],
                "B",
                r["B"],
                "ratios",
                [
                    round(t["test_over_pred"], 3)
                    if t["test_over_pred"] is not None
                    else None
                    for t in r["lags"]
                ],
                flush=True,
            )
    return out


if __name__ == "__main__":
    p = Path(sys.argv[1])
    out = run(p / "TS0012.npz")
    (p / "noise-result.json").write_text(
        json.dumps(out, indent=2, allow_nan=False) + "\n"
    )
