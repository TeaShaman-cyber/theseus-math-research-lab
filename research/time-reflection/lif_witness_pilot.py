import sys
import h5py, numpy as np, pathlib, json

p = pathlib.Path(sys.argv[1])
raw = []
off = []
sat = []
for f in sorted(p.glob("sample*.h5")):
    with h5py.File(f) as h:
        a = h["data/res0/on"][...]
        b = h["data/res0/off"][...]
        x = a.astype(float) - h["data/bg0/on"][...].mean(0)
        y = b.astype(float) - h["data/bg0/off"][...].mean(0)
        raw.append((x, y))
        off.append(y)
        sat.append((a == 65535).any((0, 1)) | (b == 65535).any((0, 1)))
# Training-only mask: positive after dark subtraction, no train saturation and mean off >500 counts.
valid = np.ones(1340, bool)
for i in [0, 1]:
    x, y = raw[i]
    valid &= (
        (~sat[i]) & (x.min((0, 1)) > 0) & (y.min((0, 1)) > 0) & (y.mean((0, 1)) > 500)
    )
target = np.flatnonzero(valid & (np.arange(1340) >= 1000) & (np.arange(1340) < 1130))


# pump-off same-delay adjacent repetition pairs; chronological order not independently established
def pairs(i, idx):
    a = off[i][:, :14, idx]
    assert np.all(a > 0)
    return (-np.log10(a[:, ::2, :] / a[:, 1::2, :])).reshape(-1, len(idx))


def pump(i, idx):
    x, y = raw[i]
    return -np.log10(x[:, :, idx].mean(1) / y[:, :, idx].mean(1))


def rms(a):
    return float(np.sqrt(np.mean(a * a)))


def ratio(a, b):
    return rms(a) / rms(b)


report = {
    "target_pixels": target.tolist(),
    "source": "zenodo:14783448",
    "train": [0, 1],
    "test": [2, 3],
    "methods": {},
}
print("target", len(target), target[[0, -1]])
for end in [900, 1000]:
    ref = np.flatnonzero(valid & (np.arange(1340) < end))
    idx = np.r_[ref, target]
    print(
        "ref",
        end,
        len(ref),
        "test saturation pixels",
        [int(sat[i][idx].sum()) for i in [2, 3]],
    )
    if any((off[i][:, :, idx] <= 0).any() for i in [2, 3]):
        raise ValueError("heldout nonpositive")
    data = [pairs(i, idx) for i in range(4)]
    X = np.concatenate([d[:, : len(ref)] for d in data[:2]])
    Y = np.concatenate([d[:, len(ref) :] for d in data[:2]])
    # fixed SVD spectral truncation, no intercept; also ridge with fixed relative penalty
    u, s, vt = np.linalg.svd(X, full_matrices=False)
    base = {
        "n_ref": len(ref),
        "n_target": len(target),
        "test_saturated_pixels": [int(sat[i][idx].sum()) for i in [2, 3]],
        "uncorrected_noise_rms_mOD": [
            1000 * rms(data[i][:, len(ref) :]) for i in [2, 3]
        ],
        "test_pump_difference_mOD": 1000 * rms(pump(2, target) - pump(3, target)),
        "models": {},
    }
    print(
        "uncorrected",
        base["uncorrected_noise_rms_mOD"],
        "pump_diff",
        base["test_pump_difference_mOD"],
    )
    for name, w in [
        (f"rank{k}", np.where(np.arange(len(s)) < k, 1 / np.maximum(s, 1e-30), 0))
        for k in [1, 4, 16, 64]
    ] + [
        ("ridge01", s / (s * s + 0.01 * s[0] ** 2)),
        ("ridge001", s / (s * s + 0.001 * s[0] ** 2)),
    ]:
        B = (vt.T * w) @ (u.T @ Y)
        L, sv, R = np.linalg.svd(B, full_matrices=False)
        for label, C, norm in [
            (name, B, sv[0]),
            (name + "_cap", (L * np.minimum(sv, 0.5)) @ R, min(sv[0], 0.5)),
        ]:
            noise = [
                ratio(
                    data[i][:, len(ref) :] - data[i][:, : len(ref)] @ C,
                    data[i][:, len(ref) :],
                )
                for i in [2, 3]
            ]
            # real scan reproducibility, not ground-truth preservation
            pp = [pump(i, target) - pump(i, ref) @ C for i in [2, 3]]
            diff = 1000 * rms(pp[0] - pp[1])
            changes = [
                ratio(pp[j] - pump(i, target), pump(i, target))
                for j, i in enumerate([2, 3])
            ]
            res = {
                "norm": float(norm),
                "noise_ratio": noise,
                "pump_diff_mOD": diff,
                "relative_pump_change": changes,
            }
            base["models"][label] = res
            print(
                end,
                label,
                round(float(norm), 4),
                [round(x, 4) for x in noise],
                round(diff, 4),
                [round(x, 4) for x in changes],
            )
    report["methods"][str(end)] = base
(p / "result.json").write_text(json.dumps(report, indent=2))
