"""Compare replay metrics to the original archived experiment."""
import json
import math
from pathlib import Path
import sys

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

if __name__ == "__main__":
    verify(Path(sys.argv[1]))
