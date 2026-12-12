"""Block-held-out linear reference prediction on ETH TS0012, no author code execution."""

import json
from pathlib import Path
import struct
import sys
import zipfile
import numpy as np


def mapped_npz(path, name):
    """Memory map uncompressed numeric NPY member; never load pickle."""
    with zipfile.ZipFile(path) as z:
        a = z.getinfo(name + ".npy")
        assert a.compress_type == zipfile.ZIP_STORED
        with z.open(a) as f:
            v = np.lib.format.read_magic(f)
            shape, order, dtype = np.lib.format._read_array_header(f, v)
            npy_header = f.tell()
        assert not dtype.hasobject
        with path.open("rb") as f:
            f.seek(a.header_offset)
            h = f.read(30)
        sig, *_, n, e = struct.unpack("<I5H3I2H", h)
        assert sig == 0x04034B50
        offset = a.header_offset + 30 + n + e + npy_header
    return np.memmap(
        path,
        dtype=dtype,
        mode="r",
        offset=offset,
        shape=shape,
        order="F" if order else "C",
    )


def features(path):
    ids = mapped_npz(path, "identifiers")
    assert np.all(np.diff(ids[:, 1]) >= 0)
    # Each retained ON/OFF block has ten stored exposures. Average first, no random split.
    groups = []
    ix = []
    for chunk in range(41):
        for block in range(80):
            for state in (0, 1):
                i = np.flatnonzero(
                    (ids[:, 0] == state) & (ids[:, 1] == chunk) & (ids[:, 2] == block)
                )
                assert len(i) == 10 and np.all(np.diff(i) == 1)
                ix.append(i[0])
                groups.append((chunk, block, state))
    ix = np.array(ix)
    g = np.array(groups)
    arrays = {}
    for name in ("XUV_spectra", "IR_spectra", "XUV_edge_spectra", "CAMERA_images"):
        src = mapped_npz(path, name)
        blocks = []
        for start in range(0, len(ix), 128):
            v = (
                src[ix[start : start + 128, None] + np.arange(10)]
                .astype(np.float64)
                .mean(1)
            )
            if name == "CAMERA_images":
                # Deterministic disjoint 4x5 pixel pooling, preserving 11x9 spatial layout.
                v = v.reshape(-1, 11, 4, 9, 5).mean((2, 4)).reshape(-1, 99)
            blocks.append(v)
        arrays[name] = np.concatenate(blocks)
        print(name, arrays[name].shape, flush=True)
    return g, arrays


def rms(a):
    return float(np.sqrt(np.mean(a * a)))


def scores(y, pred, groups, mean):
    error = y - pred
    base = y - mean
    c = np.unique(groups)
    demean = lambda a: np.concatenate(
        [a[groups == j] - a[groups == j].mean(0) for j in c]
    )
    return {
        "rms": rms(error),
        "ratio": rms(error) / rms(base),
        "within_chunk_ratio": rms(demean(error)) / rms(demean(y)),
        "per_chunk_ratio": [
            rms(error[groups == j]) / rms(base[groups == j]) for j in c
        ],
    }


def fit_predict(x, y, train, val, test, chunk):
    # Train-only standardization, covariance, and SVD. Fixed validation grid.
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
    pred = lambda B, mask: z[mask] @ B + ym
    candidates = []
    for lam in (0.001, 0.01, 0.1, 1.0, 10.0):
        B = U @ (A / (eig[:, None] + lam))
        candidates.append((rms(y[val] - pred(B, val)), "ridge", lam, B))
    for k in (4, 16, 64):
        n = min(k, len(eig))
        good = np.flatnonzero(eig > max(eig[-1] * 1e-12, 1e-14))[-n:]
        B = U[:, good] @ (A[good] / eig[good, None])
        candidates.append((rms(y[val] - pred(B, val)), "PCR", k, B))
    out = {}
    for family in ("ridge", "PCR"):
        err, kind, param, B = min(
            (a for a in candidates if a[1] == family), key=lambda a: a[0]
        )
        out[family] = {
            "param": param,
            "val_rms": err,
            "test": scores(y[test], pred(B, test), chunk[test], ym),
        }
    return out


def main(p, selected):
    cache = p / "block_features.npz"
    if cache.exists():
        with np.load(cache, allow_pickle=False) as f:
            g = f["g"]
            a = {k: f[k] for k in f.files if k != "g"}
    else:
        g, a = features(p / "TS0012.npz")
        np.savez(cache, g=g, **a)
    chunk, block, state = g.T
    train = (state == 0) & (chunk < 24)
    val = (state == 0) & (chunk >= 24) & (chunk < 31)
    test = (state == 0) & (chunk >= 31)
    y = a["XUV_spectra"]
    ir = a["IR_spectra"]
    cam = a["CAMERA_images"]
    edge = a["XUV_edge_spectra"]
    combos = {
        "SHG": ir[:, :61],
        "NIR": ir[:, 61:],
        "IR": ir,
        "camera": cam,
        "external": np.c_[ir, cam],
        "edge": edge,
        "all": np.c_[ir, cam, edge],
    }
    result = {
        "source": "TS0012_ATAS_training_data.npz",
        "counts": {
            "train": int(train.sum()),
            "val": int(val.sum()),
            "test": int(test.sum()),
        },
        "test_chunks": np.unique(chunk[test]).tolist(),
        "mean_baseline_rms": rms(y[test] - y[train].mean(0)),
        "models": {},
    }
    dest = p / "eth-linear-result.json"
    if dest.exists() and selected:
        previous = json.loads(dest.read_text())
        assert all(previous[k] == v for k, v in result.items() if k != "models")
        result["models"] = previous["models"]
    for name, x in combos.items():
        if selected and name not in selected:
            continue
        result["models"][name] = fit_predict(x, y, train, val, test, chunk)
        print(
            name,
            [
                (
                    k,
                    v["param"],
                    round(v["test"]["ratio"], 4),
                    round(v["test"]["within_chunk_ratio"], 4),
                )
                for k, v in result["models"][name].items()
            ],
            flush=True,
        )
        (p / "eth-linear-result.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main(Path(sys.argv[1]), sys.argv[2:])
