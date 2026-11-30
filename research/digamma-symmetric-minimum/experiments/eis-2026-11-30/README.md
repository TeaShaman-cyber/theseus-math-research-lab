# EIS physical relaxation pilot — 2026-11-30

Research question and original experiment: [issue #210](https://github.com/TeaShaman-cyber/theseus-math-research-lab/issues/210), [original receipt](https://github.com/TeaShaman-cyber/theseus-math-research-lab/issues/210#issuecomment-7286853323).

## Dataset attribution

Michael A. Danzer, Christian Plank and Tom Rüther (University of Bayreuth).
*Impedance data for various electrochemical and electrical systems*,
version 1.0.0, Zenodo, DOI [10.5281/zenodo.10794584](https://doi.org/10.5281/zenodo.10794584).
The six original measurement JSON files and source metadata are retained
byte-for-byte, without modifications, under their original
[CC BY 4.0 license](https://creativecommons.org/licenses/by/4.0/).
This is a subset: the six spectra actually used, not the complete Zenodo
deposit (MAT files and other artifacts are not needed for this replay).
The original metadata contains the source-file MD5 and byte lengths.
The archived files are not original Theseus measurements.
No third-party data license is changed.

## Reproduction without the original archive

Use Python 3.13 (original 3.13.18) and the hash-locked NumPy 2.2.6 /
SciPy 1.15.3 dependencies. From this directory:

```sh
sha256sum -c SHA256SUMS
python3.13 -m venv /tmp/theseus-eis-replay-env
/tmp/theseus-eis-replay-env/bin/python -m pip install --require-hashes --only-binary=:all: -r requirements.lock
scratch=$(mktemp -d)
cp *.json *.py "$scratch/"
(
  cd "$scratch"
  export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
  /tmp/theseus-eis-replay-env/bin/python fit.py
  /tmp/theseus-eis-replay-env/bin/python block.py
)
python3 verify_replay.py "$scratch"
```

Dependency installation may require PyPI or a local wheel cache; neither
calculation contacts Zenodo or any remote scientific-data service. The
verification compares holdout/training metrics for all models, both
splits, input identities and sample counts. Optimizer parameters and
floating-point metrics can vary by platform; exact output equality is
reported separately from numerical agreement. No model superiority or
physical identification is established by replay alone.

The initial split holds out every third sorted frequency; the second
holds out the middle contiguous third and is a post-pilot sensitivity
check. See the original issue receipt for model equations, limits and
interpretation. No independent specimen-level confirmation, statistical
significance or test of the digamma threshold is claimed.
