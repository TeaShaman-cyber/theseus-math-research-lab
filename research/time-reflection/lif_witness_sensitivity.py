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


def rms(a):
    return float(np.sqrt(np.mean(a * a)))


def author_cal(x, ref, target):
    d = -np.log10(x[::2, :] / x[1::2, :])
    X = d[:, ref]
    Y = d[:, target]
    return np.linalg.lstsq(X.T @ X, X.T @ Y, rcond=-1)[0]


target = np.arange(1000, 1130)
ref = np.arange(1000)
# exact published arithmetic on sorted all four scans, excluding outside ROI only on output
on = np.mean([x.mean(1) for x, y in raw], axis=0)[:, :1300]
of = np.mean([y.mean(1) for x, y in raw], axis=0)[:, :1300]
assert np.min(on) > 0 and np.min(of) > 0
d = -np.log10(on / of)
B = author_cal(of, ref, target)
z = d[:, target] - d[:, ref] @ B
z -= z[150:160].mean(0)
print(
    "author full-data ROI corrected mOD RMS",
    1000 * rms(z),
    "uncorrected",
    1000 * rms(d[:, target]),
    "norm",
    np.linalg.norm(B, 2),
)
# train-only split using all 1000 pixels with valid log means; out-of-scan repeat pairs restricted
# physically separated references 200..899, sensitivity check after pilot
ref = np.arange(200, 900)
idx = np.r_[ref, target]
assert not any(s[idx].any() for s in sat)
assert all((x[:, :, idx] > 0).all() and (y[:, :, idx] > 0).all() for x, y in raw)


def pairs(i):
    a = off[i][:, :14, idx]
    return (-np.log10(a[:, ::2, :] / a[:, 1::2, :])).reshape(-1, len(idx))


def pump(i):
    x, y = raw[i]
    return -np.log10(x[:, :, idx].mean(1) / y[:, :, idx].mean(1))


data = [pairs(i) for i in range(4)]
r = len(ref)
X = np.concatenate([d[:, :r] for d in data[:2]])
Y = np.concatenate([d[:, r:] for d in data[:2]])
u, s, vt = np.linalg.svd(X, full_matrices=False)
train_off = np.mean([y.mean(1) for y in off[:2]], axis=0)
B0 = author_cal(train_off, ref, target)
B4 = (vt[:4].T / s[:4]) @ (u[:, :4].T @ Y)
B16 = (vt[:16].T / s[:16]) @ (u[:, :16].T @ Y)
report = {
    "author_full_data": {
        "raw_rms_mOD": 1000 * rms(d[:, target]),
        "processed_rms_mOD": 1000 * rms(z),
        "spectral_norm": float(np.linalg.norm(B, 2)),
    },
    "sensitivity": {
        "ref": [200, 899],
        "target": [1000, 1129],
        "saturation_pixels": 0,
        "models": {},
    },
}
for name, B in [("author_train", B0), ("rank4", B4), ("rank16", B16)]:
    U, S, V = np.linalg.svd(B, full_matrices=False)
    for label, C in [(name, B), (name + "_cap", (U * np.minimum(S, 0.5)) @ V)]:
        rr = [rms(d[:, r:] - d[:, :r] @ C) / rms(d[:, r:]) for d in data[2:]]
        a, b = [pump(i)[:, r:] - pump(i)[:, :r] @ C for i in [2, 3]]
        before = rms(pump(2)[:, r:] - pump(3)[:, r:])
        # exact singular-direction synthetic injection: reference leakage vector magnitude 0.1 of target signal
        l, sv, v = np.linalg.svd(C, full_matrices=False)
        injection_error = np.linalg.norm(0.1 * l[:, 0] @ C)
        out = dict(
            noise_ratio=rr,
            pump_diff_ratio=rms(a - b) / before,
            norm=float(sv[0]),
            worst_injected_relative_error=float(injection_error),
        )
        assert np.isclose(injection_error, 0.1 * sv[0])
        if label.endswith("_cap"):
            assert injection_error <= 0.05 + 1e-12
        report["sensitivity"]["models"][label] = out
        print(label, json.dumps(out))
(p / "author-result.json").write_text(json.dumps(report, indent=2))
