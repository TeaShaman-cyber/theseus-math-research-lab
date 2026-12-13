"""Conditional ideal half-LSB budget, observed OFF anchors only."""

import json
from pathlib import Path
import sys
import numpy as np
from eth_graphite_compare import fit, predict
from eth_local_affine import reduce_ir
from eth_variance_floor import get_moments, slope


def quantization_envelope(s, q, t, rho, delta):
    v = s["v"]
    ds = np.minimum(2, np.sqrt(v) * delta / ((1 + rho) * np.maximum(v, t)))
    return delta + ds * np.abs(q - s["mx"])


def run(p, name):
    load = lambda k: np.load(p / (k + ".npy"), allow_pickle=False)
    y0 = load("target0")
    en = load("energy")
    roi = (en >= 41.5) & (en <= 42.5)
    x0 = np.c_[reduce_ir(load("IR0")), load("camera0")]
    x1 = np.c_[reduce_ir(load("IR1")), load("camera1")]
    c = np.repeat(np.arange(48), 120)
    j = np.tile(np.arange(120), 48)
    tr = (c < 28) if name == "frozen" else (j % 2 == 0) & ((c < 28) | (c >= 36))
    p0, m = fit(x0, y0, tr, 0.001)
    p1 = predict(x1, m)
    y0 = y0.reshape(48, 120, -1).astype(float)[28:]
    p0 = p0.reshape(48, 120, -1)[28:]
    p1 = p1.reshape(48, 120, -1)[28:]
    s = get_moments(y0, p0)
    scale = np.maximum(np.median(s["v"][:8], axis=(0, 1)), 1e-20)
    s = {k: v[8:] for k, v in s.items()}
    q = p1[8:, 1::2]
    rho = 1.0 if name == "frozen" else 10.0
    delta = 1 / (2 * 65199)
    eta = 1 - 10 ** (-0.1 / 1000)
    factor = json.loads((p / "variance-floor-result.json").read_text())[name][
        "selected_factor"
    ]
    result = {
        "delta": delta,
        "eta": eta,
        "necessary_nominal_intensity_floor": delta / eta,
        "cases": [],
    }
    for f in (0.0, factor):
        t = np.maximum(f * scale, 1e-20)
        a = slope(s["c"], s["v"], t, rho)
        ref = s["my"] + a * (q - s["mx"])
        assert np.all(ref > 0)
        bound = quantization_envelope(s, q, t, rho, delta) / ref
        witness = delta / ref
        good = bound <= eta
        bad = witness > eta
        assert not np.any(good & bad)
        row = {
            "factor": f,
            "coverage": float(good.mean()),
            "failure_witness": float(bad.mean()),
            "roi_coverage": float(good[..., roi].mean()),
            "roi_failure_witness": float(bad[..., roi].mean()),
            "nominal_reference_quantiles": np.quantile(
                ref, [0, 0.01, 0.5, 0.99, 1]
            ).tolist(),
        }
        result["cases"].append(row)
        print(name, row, flush=True)
    dest = p / "quantization-budget-result.json"
    d = json.loads(dest.read_text()) if dest.exists() else {}
    d[name] = result
    dest.write_text(json.dumps(d, indent=2) + "\n")


if __name__ == "__main__":
    run(Path(sys.argv[1]), sys.argv[2])
