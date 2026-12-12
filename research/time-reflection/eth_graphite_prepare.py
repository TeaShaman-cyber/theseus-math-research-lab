"""Aggregate verified TS0036 members in bounded memory, no object arrays."""

import json
from pathlib import Path
import sys
import zipfile
import numpy as np
from eth_linear_pilot import mapped_npz


def stream_rows(z, key):
    with z.open(key + ".npy") as f:
        v = np.lib.format.read_magic(f)
        shape, order, dtype = np.lib.format._read_array_header(f, v)
        assert not order and not dtype.hasobject and len(shape) == 2
        for n in range(0, shape[0], 1024):
            k = min(1024, shape[0] - n)
            b = f.read(k * shape[1] * dtype.itemsize)
            assert len(b) == k * shape[1] * dtype.itemsize
            yield np.frombuffer(b, dtype).reshape(k, shape[1])


def prepare(p, state, channel):
    src = p / "TS0036_ATAS_training_data.npz"
    pred = p / "TS0036_targets_and_predictions.npz"
    ids = mapped_npz(src, "identifiers")
    ii = np.flatnonzero(ids[:, 0] == state)
    g = ids[ii, 1:]
    bound = np.r_[0, np.flatnonzero(np.any(np.diff(g, axis=0), axis=1)) + 1, len(ii)]
    assert len(bound) == 5761
    assert np.array_equal(
        g[bound[:-1]], np.array([(c, b) for c in range(48) for b in range(120)])
    )
    counts = np.diff(bound)
    e = mapped_npz(src, "XUV_energy_eV")
    with np.load(pred, allow_pickle=False) as f:
        en = f["XUV_energy_eV"]
    ix = np.searchsorted(e, en)
    assert np.array_equal(e[ix], en)
    np.save(p / "energy.npy", en)
    result = []
    audit = {}
    if channel in ("target", "nn"):
        key = (
            ("on_targets" if state else "off_targets")
            if channel == "target"
            else "on_predictions"
        )
        assert state == 1 or channel != "nn"
        out = np.empty((len(ii), len(ix)), dtype=np.float32)
        with zipfile.ZipFile(pred) as z:
            start = 0
            raw = mapped_npz(src, "XUV_spectra") if channel == "target" else None
            for b in stream_rows(z, key):
                if raw is not None:
                    q = (
                        (raw[ii[start : start + len(b), None], ix] - 336) / 65199
                    ).astype(np.float32)
                    assert np.array_equal(q, b)
                out[start : start + len(b)] = b
                start += len(b)
            assert start == len(ii)
        audit = {
            "nonpositive": int(np.sum(out <= 0)),
            "min": float(out.min()),
            "max": float(out.max()),
        }
        result = (
            np.add.reduceat(out.astype(np.float64), bound[:-1], axis=0)
            / counts[:, None]
        )
        del out
    else:
        raw = mapped_npz(
            src,
            {"camera": "CAMERA_images", "IR": "IR_spectra", "edge": "XUV_spectra"}[
                channel
            ],
        )
        sat = zero = 0
        mx = 0
        edge = np.setdiff1d(np.arange(len(e)), ix)
        for a, b in zip(bound[:-1], bound[1:]):
            q = raw[ii[a:b]]
            if channel == "edge":
                q = q[:, edge]
            sat += int((q == 65535).sum())
            zero += int((q == 0).sum())
            mx = max(mx, int(q.max()))
            avg = q.mean(0, dtype=np.float64)
            if channel == "camera":
                avg = avg.reshape(9, 5, 17, 3).mean((1, 3)).ravel()
            result.append(avg)
        audit = {"saturated": sat, "zero": zero, "max": mx}
    result = np.asarray(result, dtype=np.float32)
    assert np.isfinite(result).all()
    np.save(p / f"{channel}{state}.npy", result)
    receipt = {
        "shape": list(result.shape),
        "counts": dict(
            zip(*[a.tolist() for a in np.unique(counts, return_counts=True)])
        ),
        "audit": audit,
    }
    (p / f"{channel}{state}.json").write_text(json.dumps(receipt, indent=2))
    print(state, channel, receipt, flush=True)


if __name__ == "__main__":
    prepare(Path(sys.argv[1]), int(sys.argv[2]), sys.argv[3])
