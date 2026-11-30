"""Compare replay metrics to the original archived experiment."""
import json
import math
from pathlib import Path
import sys
import os
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent

def verify(scratch):
    for name in ("results.json", "block-results.json"):
        original = (HERE / name).read_bytes()
        replay = (scratch / name).read_bytes()
        print(name, "byte-identical:", original == replay)
        expected = json.loads(original)
        actual = json.loads(replay)
        if name == "results.json":
            expected, actual = expected["spectra"], actual["spectra"]
        if expected.keys() != actual.keys():
            raise ValueError("spectrum identity mismatch")
        for key, spectrum in expected.items():
            observed = actual[key]
            for field in ("sha256", "n_train", "n_holdout"):
                if spectrum[field] != observed[field]:
                    raise ValueError(f"{key}: {field} mismatch")
            if spectrum["models"].keys() != observed["models"].keys():
                raise ValueError(f"{key}: model inventory mismatch")
            for model, result in spectrum["models"].items():
                for split in ("train", "holdout"):
                    for metric, value in result[split].items():
                        candidate = observed["models"][model][split][metric]
                        if not math.isclose(value, candidate, rel_tol=1e-5, abs_tol=1e-9):
                            raise ValueError(f"{key}/{model}/{split}/{metric}: {value} != {candidate}")
    print("REPLAY_PASS")

def main():
    if len(sys.argv) != 1:
        raise SystemExit("no path arguments accepted")
    with TemporaryDirectory(prefix="theseus-eis-") as directory:
        scratch = Path(directory)
        names = ("dlc.json", "ht_pem.json", "li_ion_a123.json",
                 "li_ion_panasonic.json", "rfb.json", "rlc_circuit.json",
                 "metadata.json", "SHA256SUMS", "fit.py", "block.py")
        for name in names:
            shutil.copyfile(HERE / name, scratch / name)
        env = {**os.environ, "OPENBLAS_NUM_THREADS": "1", "OMP_NUM_THREADS": "1"}
        for script in ("fit.py", "block.py"):
            subprocess.run([sys.executable, script], cwd=scratch, env=env, check=True)
        verify(scratch)

if __name__ == "__main__":
    main()
