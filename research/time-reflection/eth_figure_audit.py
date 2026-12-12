"""Audit published ETH ATAS figure tables; no raw-shot or model-training claim."""

import hashlib
import json
from pathlib import Path
import sys
import zlib
import numpy as np


def audit(p):
    def read(name):
        x = np.loadtxt(p / (name + ".csv"), delimiter=",", skiprows=1)
        assert np.isfinite(x).all()
        return x

    def rms(x):
        return float(np.sqrt(np.mean(x * x)))

    def stats(x):
        return dict(
            min=float(np.min(x)), median=float(np.median(x)), max=float(np.max(x))
        )

    s = read("noise_floor_std_deviations")
    e, old, new = s.T
    assert (old > 0).all() and (new > 0).all()
    shot = read("shot_noise_floor")
    assert (
        (np.diff(shot[:, 0]) > 0).all()
        and e.min() >= shot[0, 0]
        and e.max() <= shot[-1, 0]
    )
    floor = np.interp(e, shot[:, 0], shot[:, 1])
    o = read("ATAS_data_on_off")
    n = read("ATAS_data_neural_network")
    residual = read("denoising_residual_map")
    assert (
        np.array_equal(e, o[:, 0])
        and np.array_equal(e, n[:, 0])
        and np.array_equal(e, residual[:, 0])
    )

    def times(name):
        return np.array(
            [
                float(v)
                for v in (p / (name + ".csv"))
                .read_text()
                .splitlines()[0]
                .split(",")[1:]
            ]
        )

    t = times("ATAS_data_on_off")
    assert np.array_equal(t, times("ATAS_data_neural_network")) and np.array_equal(
        t, times("denoising_residual_map")
    )
    d = n[:, 1:] - o[:, 1:]
    line = read("ATAS_data_lineouts")
    assert np.array_equal(line[:, 0], t)
    m = (e >= 41.5) & (e <= 42.5)
    rois = {}
    for label, mask in [("all", np.ones(len(e), bool)), ("41.5-42.5", m)]:
        rois[label] = dict(
            pixels=int(mask.sum()),
            pooled_std_ratio=rms(new[mask]) / rms(old[mask]),
            pointwise_ratio=stats(new[mask] / old[mask]),
            nn_shot_ratio=stats(new[mask] / floor[mask]),
            fraction_within_2_shot=float(np.mean(new[mask] <= 2 * floor[mask])),
            improved=int(np.sum(new[mask] < old[mask])),
        )
    # Published error bars are SD, not independent-shot estimates.
    lineout = dict(
        error_ratio=stats(line[:, 2] / line[:, 4]),
        pooled_error_ratio=rms(line[:, 2]) / rms(line[:, 4]),
        before_zero_mean_change=float(np.mean((line[:, 1] - line[:, 3])[t < 0])),
        after_zero_mean_change=float(np.mean((line[:, 1] - line[:, 3])[t >= 0])),
    )
    # Single-feature standardized least-squares residual, descriptive only.
    corr = [
        read(k)
        for k in (
            "ir_xuv_correlation_map",
            "camera_correlation_x",
            "camera_correlation_y",
        )
    ]
    assert all(np.array_equal(c[:, 0], corr[0][:, 0]) for c in corr)
    cenergy = corr[0][:, 0]
    mx = np.stack([np.max(np.abs(c[:, 1:]), axis=1) for c in corr], axis=1)
    assert (mx <= 1 + 1e-12).all()
    cm = (cenergy >= 41.5) & (cenergy <= 42.5)
    both = np.max(mx, axis=1)
    cstats = {}
    for label, mask in [("all", np.ones(len(cenergy), bool)), ("41.5-42.5", cm)]:
        cstats[label] = dict(
            pixels=int(mask.sum()),
            max_abs_r_by_channel=[stats(mx[mask, j]) for j in range(3)],
            best_single_feature_residual_rms=stats(
                np.sqrt(np.maximum(0, 1 - both[mask] ** 2))
            ),
            best_channel_counts=np.bincount(
                np.argmax(mx[mask], axis=1), minlength=3
            ).tolist(),
        )
    # No assumption that the published residual has the same processing as Fig.3.
    r = residual[:, 1:]
    diff = dict(
        shape=list(d.shape),
        nn_minus_onoff_rms=rms(d),
        fig4_residual_rms=rms(r),
        difference_rms=rms(d - r),
        opposite_difference_rms=rms(d + r),
        correlation=float(np.corrcoef(d.ravel(), r.ravel())[0, 1]),
        time_centered_difference_rms=rms(
            (d - d.mean(1, keepdims=True)) - (r - r.mean(1, keepdims=True))
        ),
    )
    return dict(
        noise=rois,
        lineout=lineout,
        correlation=cstats,
        figure_residual_check=diff,
        limits="Published aggregate tables only; no joint input covariance, chronological raw split, or true-signal labels.",
    )


if __name__ == "__main__":
    p = Path(sys.argv[1])
    result = audit(p)
    (p / "eth-audit-result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))
