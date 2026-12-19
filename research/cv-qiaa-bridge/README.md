# CV-QIAA: bounded Boltzmann-to-wave checks

This directory collects the finite research artifacts for Yuri's CV-QIAA proposal. It does not validate a physical optical implementation or claim that the full architecture performs real-time quantum mechanics.

## Exact packet sent to Yuri

These four files are byte-for-byte copies of the source artifacts sent by email on 2026-12-18:

- `cv-qiaa-bridge-evidence.md` — bounded findings and open questions.
- `cv-qiaa-bridge-core.lean` — finite two-state formalization.
- `cv-qiaa-rbm-probe.py` — exact-rational toy RBM comparison.
- `cv-qiaa-claims-probe.py` — finite numerical checks of selected claims.

`SHA256SUMS` records their original hashes; `python-probe-results.json` captures the two Python probes and interpreter version from that publication pass. Verify the copied packet with `sha256sum --check SHA256SUMS`.

The earlier Lean check used the project's GitHub Actions route. This publication commit does not constitute a new Actions run and does not include a per-run receipt.

## Additional research files

The other files in this directory are the expanded working set from the research branch: `core.lean`, `experiment.py`, `rbm_probe.py`, `cv_qiaa_claims.py`, `rbm_probe.md`, and `cv_qiaa_claims.md`. They are separate research artifacts, not byte-for-byte replacements for the emailed packet.

The formal witness covers a reversible two-state stochastic generator and its symmetric operator. The RBM probe distinguishes classical hidden-state marginalization from one particular coherent amplitude-sum substitution. The numerical probes check only the listed finite identities and examples. None establishes that the full CV-QIAA equations instantiate these constructions, that the hardware preserves phase, or that its readout implements unitary evolution.

## Reproduction

For the exact emailed Python packet, run from this directory:

```sh
python3 cv-qiaa-rbm-probe.py
python3 cv-qiaa-claims-probe.py
sha256sum --check SHA256SUMS
```

For the expanded Python probes, run:

```sh
python3 experiment.py
python3 rbm_probe.py
python3 cv_qiaa_claims.py
```

The Lean sources require the pinned Lean/mathlib environment used by the project. The exact packet imports `Mathlib.Tactic.Ring`; the expanded witness was recorded against Lean `v4.37.0-rc1` and mathlib revision `7dde1da6462d490beca415534c082b4f0435c9a9`.

## Project context

The broader CV-QIAA findings and physical-readout questions are tracked in [theseus-materials-lab issue #34](https://github.com/TeaShaman-cyber/theseus-materials-lab/issues/34). This folder is a bounded companion packet, not a claim that the full architecture has been independently validated.
