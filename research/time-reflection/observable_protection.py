"""Exploratory protection of measured spectral observables and reference templates."""

import hashlib
import json
from pathlib import Path
import sys
import numpy as np
from polarization_transfer import CAP, NREF, TARGET, load, pairs, rms, train


def basis(energy, bands):
    W = np.stack(
        [((energy >= lo) & (energy < hi)).astype(float) for lo, hi in bands], axis=1
    )
    assert (W.sum(0) > 0).all()
    return W / np.linalg.norm(W, axis=0)


def output_protect(B, Q, alpha=1.0):
    return B - alpha * (B @ Q) @ Q.T


def input_protect(B, U):
    return B - U @ (U.T @ B)


def cap(B):
    U, s, V = np.linalg.svd(B, full_matrices=False)
    return (U * np.minimum(s, CAP)) @ V


def pump(x, y, vx, vy):
    valid = vx & vy
    assert valid.all()
    return -np.log10(x.mean(-2) / y.mean(-2))


def fit_rank4(X, Y):
    u, s, vt = np.linalg.svd(X, full_matrices=False)
    return cap((vt[:4].T / s[:4]) @ (u[:, :4].T @ Y))


def prepare(p):
    train(p)
    with np.load(p / "frozen.npz", allow_pickle=False) as f:
        B = f["C"]
    a, b = np.polyfit(
        [577, 635, 655, 666, 1035.5, 1119, 1137.5],
        [27.2, 26.31, 25.99, 25.85, 20.7, 19.5, 19.2],
        1,
    )
    en = 1239.843 / (a * TARGET + b)
    Q = basis(en, [(i, i + 1) for i in range(59, 64)])
    # Protect weak bands (59–61 eV) or all five bin means, exactly or halfway.
    maps = {
        "raw": np.zeros_like(B),
        "cap": B,
        "weak_exact": output_protect(B, Q[:, :2]),
        "all_exact": output_protect(B, Q),
        "all_half": output_protect(B, Q, 0.5),
    }
    D = []
    Z = []
    for i in range(2):
        x, y, vx, vy = load(p / f"train{i}.h5")
        d = pump(x, y, vx, vy)
        D.append(d - d[150:160].mean(0))
        z, n = pairs(y, vy)
        assert len(z) == n
        Z.append(z)
    # Empirical reference templates from averaged training pump contrast.
    # Includes nuisance; not a calibrated physical signal subspace.
    ref = np.mean(D, axis=0)[:, :NREF]
    _, s, V = np.linalg.svd(ref, full_matrices=False)
    z = np.concatenate(Z)
    X, Y = z[:, :NREF], z[:, NREF:]
    for k in (1, 4, 8):
        U = V[:k].T
        maps[f"input{k}"] = input_protect(B, U)
        Xp = X - (X @ U) @ U.T
        maps[f"refit{k}"] = input_protect(fit_rank4(Xp, Y), U)
        for label in (f"input{k}", f"refit{k}"):
            assert np.linalg.norm(U.T @ maps[label]) < 1e-12
    for M in maps.values():
        assert np.linalg.norm(M, 2) <= CAP + 1e-12
    assert np.linalg.norm(maps["weak_exact"] @ Q[:, :2]) < 1e-12
    assert np.linalg.norm(maps["all_exact"] @ Q) < 1e-12
    assert np.allclose(maps["all_half"] @ Q, 0.5 * B @ Q, atol=1e-13)
    np.savez(p / "protected.npz", **maps, Q=Q, en=en, ref_basis=V[:8].T, ref_s=s)
    print(
        "PROTECTION_MAPS_FROZEN",
        hashlib.sha256((p / "protected.npz").read_bytes()).hexdigest(),
    )


def run(p):
    with np.load(p / "protected.npz", allow_pickle=False) as f:
        Q, en, U, s = f["Q"], f["en"], f["ref_basis"], f["ref_s"]
        maps = {k: f[k] for k in f.files if k not in ("Q", "en", "ref_basis", "ref_s")}
    time = -(np.arange(100) * 0.1 + 3 - 11.1) * 6.6
    near = np.abs(time) <= 5
    totals = {
        k: dict(sse=0.0, band=np.zeros(5), rest=0.0, ratios=[], band_invariance=0.0)
        for k in maps
    }
    results = {k: [] for k in maps}
    rawref = []
    for path in sorted(p.glob("pol*.h5")):
        x, y, vx, vy = load(path)
        d = pump(x, y, vx, vy)
        d = d - d[30:40].mean(0)
        rawref.append(d[:, :, :NREF])
        for j in range(2):
            z, n = pairs(y[:, j], vy[:, j])
            assert len(z) == n == 500
            X, Y = z[:, :NREF], z[:, NREF:]
            for k, M in maps.items():
                res = Y - X @ M
                entry = totals[k]
                zq = res @ Q
                entry["sse"] += float(np.sum(res**2))
                entry["band"] += np.sum(zq**2, axis=0)
                entry["rest"] += float(np.sum((res - zq @ Q.T) ** 2))
                entry["ratios"].append(rms(res) / rms(Y))
                entry["band_invariance"] = max(
                    entry["band_invariance"],
                    float(np.max(np.abs((res - Y) @ Q[:, :2]))),
                )
                assert np.isclose(
                    np.sum(res**2),
                    np.sum(zq**2) + np.sum((res - zq @ Q.T) ** 2),
                    rtol=1e-12,
                )
        for k, M in maps.items():
            results[k].append(d[:, :, NREF:] - d[:, :, :NREF] @ M)
    raw = np.array(results["raw"])
    base = totals["raw"]
    rawmean = raw.mean(0)
    rawpol = rawmean[:, 1] - rawmean[:, 0]
    rep = {
        "map_sha256": hashlib.sha256((p / "protected.npz").read_bytes()).hexdigest(),
        "methods": {},
    }
    for k, M in maps.items():
        t = totals[k]
        v = np.array(results[k])
        mean = v.mean(0)
        pol = mean[:, 1] - mean[:, 0]
        report = {
            "norm": float(np.linalg.norm(M, 2)),
            "pooled_noise_ratio": float(np.sqrt(t["sse"] / base["sse"])),
            "band_noise_ratios": np.sqrt(t["band"] / base["band"]).tolist(),
            "complement_noise_ratio": float(np.sqrt(t["rest"] / base["rest"])),
            "improved_states": sum(a < 1 for a in t["ratios"]),
            "state_range": [min(t["ratios"]), max(t["ratios"])],
            "polarization_map_change": rms((pol - rawpol)[near]) / rms(rawpol[near]),
            "mean_pump_change": rms(mean - rawmean) / rms(rawmean),
            "band_mean_mOD": [
                float(1000 * pol[near][:, (en >= i) & (en < i + 1)].mean())
                for i in range(59, 64)
            ],
            "max_weak_noise_observable_change": t["band_invariance"],
            "directional_gains": np.linalg.norm(M @ Q, axis=0).tolist(),
            "scan_dispersion_ratio": rms(v - mean) / rms(raw - rawmean),
        }
        if k in ("weak_exact", "all_exact"):
            assert np.allclose((pol - rawpol) @ Q[:, :2], 0, atol=1e-13)
            assert np.allclose(np.array(report["band_noise_ratios"])[:2], 1, atol=1e-13)
        if k == "all_exact":
            assert np.allclose(report["band_noise_ratios"], 1, atol=1e-13)
        rep["methods"][k] = report
        print(
            k,
            "rms",
            round(report["pooled_noise_ratio"], 5),
            "bands",
            np.round(report["band_noise_ratios"], 4),
            "complement",
            round(report["complement_noise_ratio"], 5),
            "pol change",
            round(report["polarization_map_change"], 5),
            "means",
            np.round(report["band_mean_mOD"], 4),
            "improved",
            report["improved_states"],
        )
    x = np.array(rawref).mean(0).reshape(-1, NREF)
    rep["reference_template_train_energy_fraction"] = {
        str(k): float(np.sum(s[:k] ** 2) / np.sum(s**2)) for k in (1, 4, 8)
    }
    rep["observed_test_reference_template_energy_fraction"] = {
        str(k): float(np.sum((x @ U[:, :k]) ** 2) / np.sum(x**2)) for k in (1, 4, 8)
    }
    print(
        "template energy",
        rep["reference_template_train_energy_fraction"],
        rep["observed_test_reference_template_energy_fraction"],
    )
    rep["raw_band_energy_fraction"] = float(base["band"].sum() / base["sse"])
    print("band energy fraction", rep["raw_band_energy_fraction"])
    (p / "protection-result.json").write_text(json.dumps(rep, indent=2) + "\n")


if __name__ == "__main__":
    p = Path(sys.argv[1])
    prepare(p)
    run(p)
