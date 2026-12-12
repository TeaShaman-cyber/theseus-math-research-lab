# Frozen LiF witness transfer to a separate polarization acquisition (#270)

Source: https://doi.org/10.5281/zenodo.14783448, LiF_Polarization_Meas.py (publisher MD5 eed45faa6c3b4ddc94b07c453dc97ad3, read statically; not executed). Prior experiment LIF_WITNESS.md at 3b06f1d14a34f0542f449caa919b3c3fcb092bf9. Not a time-reflection experiment or evidence of hardware computing performance.

## Frozen protocol

Fetch only eleven exact keys in polarization-manifest.json from the Zenodo metadata API; verify MD5, size and SHA256, name each file as the manifest name in disposable scratch. Python 3.12, numpy 1.26.4, h5py 3.15.1, OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1. Run polarization_transfer.py SCRATCH train then polarization_transfer.py SCRATCH test. Output frozen.npz and polarization-result.json in scratch. Train uses stabilized sample scans 000/001 (May 16); reproduces previous rank4 operator spectral norm .8067975483603153 and clipped cap .5; frozen NPZ SHA256 2c19ddf44f25da992ee0f6da525824f242d5043be337b9804940035696bd57f3 before fetching nine polarization scans (May 7). Frozen bytes and prior report fields exactly reproduced on rerun. No re-fitting on test data. Fixed reference pixels 200..899, target 1000..1129, same dark subtraction per file, saturation and nonpositive exclusion over entire fixed band, paired pump-off repetitions at each delay and waveplate state. Nine files of shape (100,2,10,1340) before pixel selection. All 9000 nonoverlapping pump-off contrasts and 18000 matched on/off repetition positions valid. These are stored repetitions, not established independent laser shots. Source script uses same wavelength calibration, 100 delays and two waveplate positions (0 and 45 degrees); use its heat subtraction rows 30:40, no Fourier highpass or fitted line shape. Polarization difference = position 1 minus position 0. Descriptive mean contrasts in prespecified 1 eV bins 59..64 eV and absolute delay <=5 fs; not a fit to particular excitons, nor full 56..73 eV spectrum.

## Results

Pooled pump-off RMS ratio .8340004 uncapped, .8401931 capped; 18/18 scan-waveplate conditions improve for both, capped range .7900602..9359541. Ratios relative to raw scan-to-scan dispersion .84762/.84949, odd/even scan group discrepancy .85174/.84257. Scan groups are descriptive, not independent confidence intervals. Transfer effect is weaker than previous stabilized acquisition (capped ratios .65211/.64717).

Mean polarization difference near time zero (mOD), raw / rank4 / capped:
- 59–60 eV: -.51061 / -1.63572 / -1.38734
- 60–61 eV: -.11211 / -1.25464 / -1.00508
- 61–62 eV: 9.85440 / 9.25762 / 9.53741
- 62–63 eV: -10.66291 / -10.96999 / -10.63404
- 63–64 eV: 3.09411 / 2.44612 / 2.72399

Global near-zero polarization map changes by relative RMS .17881/.12198, mean pump map changes .27443/.19116. Strong adjacent bands stable in this descriptive comparison, weaker bands can change substantially; raw map is not true signal. Observed reference/target mean pump map norm ratio .7695975 (different numbers of pixels, Euclidean/Frobenius norm; includes nuisance); does not demonstrate physical leakage <= .1. No claim measured 5% preservation.

## Observable-specific bound and next question

For a fixed target linear observable w, leakage e introduces error |e M w| <= ||e||_2 ||M w||_2, hence directional gain ||M w||/||w|| <= ||M||_2. For the five energy-bin mean weights, cap directional gains .240749/.258328/.260255/.286908/.222657. This is the norm of the relevant linear functional, not relative error in the actual measured bin; near cancellation of true signal may make relative error arbitrarily large. Existing Cauchy–Schwarz evidence from prior Repo Search request 3de6fe4d61ab467686e5bd71d2b4fe97 reused; no new Lean result. The important next step is a physical calibration of leakage or a direction-specific constraint on measured spectral observables, rather than selecting rank solely from background RMS. Compare author-style edge referencing with frozen directional controls on separate calibration data. The previous acquisition already motivated rank/cap; the new scan run is held out from fitting, but after earlier exploratory selection, not a fully preregistered publication result.

## Lifecycle

Two training and nine test files, 122,961,328 raw bytes, RAM scratch /dev/shm/math270-pol.RvWSCT; SHA256 manifest and aggregate derived results archived. No raw files or persistent dependencies in Git. Retire scratch after remote archive verification; report exact cleanup in issue. No new services, external messages, merge or publication.
