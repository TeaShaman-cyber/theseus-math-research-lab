"""Audit archived numeric code limits; not a physical detector saturation certificate."""

import json
from pathlib import Path
import sys
import numpy as np
from eth_linear_pilot import mapped_npz


def audit(path):
    ids = mapped_npz(path, "identifiers")
    out = {}
    for name in ("XUV_spectra", "IR_spectra", "XUV_edge_spectra", "CAMERA_images"):
        v = mapped_npz(path, name)
        entry = {}
        for state in (0, 1, 2, 3):
            ii = np.flatnonzero(ids[:, 0] == state)
            sat = zero = total = rows_sat = mx = 0
            for start in range(0, len(ii), 512):
                b = v[ii[start : start + 512]].reshape(-1, int(np.prod(v.shape[1:])))
                sat += int((b == 65535).sum())
                zero += int((b == 0).sum())
                total += b.size
                rows_sat += int((b == 65535).any(1).sum())
                mx = max(mx, int(b.max()))
            entry[str(state)] = {
                "rows": len(ii),
                "values": total,
                "saturated": sat,
                "rows_saturated": rows_sat,
                "zeros": zero,
                "max": mx,
            }
        out[name] = entry
    return out


if __name__ == "__main__":
    p = Path(sys.argv[1])
    (p / "saturation.json").write_text(
        json.dumps(audit(p / "TS0012.npz"), indent=2) + "\n"
    )
