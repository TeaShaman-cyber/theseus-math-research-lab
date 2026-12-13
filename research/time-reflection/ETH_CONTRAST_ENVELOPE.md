# TS0012: empirical contrast envelopes and allocation transfer (#270)

Continuation of ETH_NOISE_STRUCTURE.md (8991abf92b2a9b08fcebd270e0688582bfa6c818). Public ETH data DOI 10.3929/ethz-c-000784960, paper DOI 10.1364/OE.581998. Exact TS0012 source SHA256 8dfe6c54bcb01234c717fe0d36df1f7cfeeb38cff69c08cd39336e5b51eadf28, CRC32 4a621f94, 501696252 bytes verified via the same range route. No author code, pickle, or raw-data republication. Same exploratory acquisition and previously inspected partition. No physical timestamps. This is OFF-only counterfactual contrast scoring, not implementation of a real switched experiment.

## Model-free finite empirical certificate

Let Q be an orthonormal basis for the subspace perpendicular to the constant and order-index vectors in a window of N observations. Every affine-cancelling contrast w lies in range Q, so w=Qv. For a finite set of windows x_i, define C=mean_i (Q^T x_i)(Q^T x_i)^T. Then empirical mean squared contrast is exactly v^T C v (uncentered second moment, not covariance about an estimated mean; preserves any systematic contrast offset). A scalar U bounds all affine-cancelling contrasts relative to SPD nominal C0 iff C<=U C0 in Loewner order; least U is largest eigenvalue of C0^(-1/2) C C0^(-1/2) by Rayleigh quotient. Implementation uses Cholesky whitening and symmetric eigensolve; numerical FP64 diagnostic, not interval-certified eigenvalues. Related analytic prior envelope theorem COVARIANCE_ROBUSTNESS.md; Repo Search 8cd320242240419cbd2325bb02a57579 FOUND lexical SPD and positive quadratic-form results across 56 available corpora. No new Lean run. This identity concerns finite observed windows; no guarantee for a future population without additional stability assumptions.

Six fixed scalar channels as in previous diagnostic. Two time-index scales: ten OFF exposures per block (80 windows per chunk); twelve consecutive OFF block means, nonoverlapping, 6 windows per chunk (first72 of80 blocks; discard last8 by fixed rule). No cross-boundary contrasts or elapsed-time assumption. Per-chunk second-moment matrices, train nominal C0 average chunks0–23. Cholesky succeeded, spectra stored. Matrix envelope factors U_train=max generalized eigenvalue over early24; U_cal=max over early31 including calibration chunks24–30. Freeze before testing chunks31–40. Test catalogue: all equal-within-class weights satisfying sum w=0 and sum t*w_t=0, positive sum1, both classes nonempty, 46 patterns at N10 and136 at N12 (complementary labels both included). Contrast-specific bound max empirical moment over early24 or31 vs universal matrix envelope; coverage is descriptive fraction of (pattern, test chunk) pairs, not probability/confidence or independent trials. Full-subspace coverage counts whole test chunk matrices satisfying Loewner bound. Compare fixed nominal plan minimizing training pooled moment and robust plan minimizing maximum moment across early31, versus oracle minimizing pooled test moment; oracle is a retrospective comparator, not deployable. No physical switching cost or actual state change; all observations are OFF. Under this scoring, all windows share archived observation conditions; signal and reference labels are hypothetical. Equal class weights chosen for comparison to previous schedule work, not claim of optimal arbitrary weights.

## Results

| channel/scale | calibrated universal factor | largest test factor | full-subspace test chunks covered | direct catalogue coverage | matrix catalogue coverage |
|---|---:|---:|---:|---:|---:|
| XUV exposures | 1.899 | 1.698 | 10/10 | .9957 | 1 |
| XUV blocks | 7.499 | 8.014 | 8/10 | .9676 | 1 |
| XUV ROI exposures | 1.941 | 1.895 | 10/10 | .9783 | 1 |
| XUV ROI blocks | 8.140 | 8.272 | 9/10 | .9368 | 1 |
| SHG exposures | 3.712 | 1.506 | 10/10 | 1 | 1 |
| SHG blocks | 7.623 | 5.346 | 10/10 | .9926 | 1 |
| NIR exposures | 3.651 | 1.275 | 10/10 | 1 | 1 |
| NIR blocks | 7.429 | 4.614 | 10/10 | .9971 | 1 |
| camera exposures | 2.286 | 1.914 | 10/10 | .9957 | 1 |
| camera blocks | 10.258 | 8.046 | 10/10 | .9809 | 1 |
| edge exposures | 2.002 | 1.850 | 10/10 | .9435 | 1 |
| edge blocks | 7.430 | 8.072 | 8/10 | .9706 | 1 |

All 12 pooled test matrices covered (max pooled factor2.796), but 5 channel/chunk full-subspace violations at block scale. Finite catalogue universal bounds cover all 10920 pattern/chunk/channel comparisons, even where full-subspace fails. Direct tighter bounds fail on some directions, edge block max violation1.824x. Universal calibrated multiplier / median direction-specific multiplier at block scale2.63–3.517, exposure1.378–1.613. Block matrices per chunk rank<=6 in dimension10 (small sample), while exposure 80 windows in dimension8. Do not equate wider envelopes with intrinsic physical nonstationarity or interpret small oracle moments from six windows as stable population optima. Unregularized pooled nominal SPD; no tuning of covariance regularization or thresholds on test.

Fixed nominal versus robust pooled test regret ratios (1=retrospective best catalogue plan): exposure XUV1/1, ROI1/1, SHG1/1, NIR1/1.016, camera1/1, edge1/1.029; blocks XUV1.498/1, ROI1.933/1.933, SHG1.408/1.408, NIR1.372/1.442, camera1.406/1.645, edge2.124/1. Thus robust max-early moment optimization helps some channels and hurts others, not uniformly superior. Worst test-chunk regret can be very large (camera nominal18.013, robust25.852); local oracle scores subject to small-window overfitting. XUV block nominal RSSRSRSRRSRS, robust SRSSRSSRSSRS equals pooled test winner (also a previous synthetic optimum, but no causal physical confirmation). ROI block robust still1.933x pooled oracle. No real timing/switching/reference-transfer guarantee; no claim that an OFF-only pseudo-plan is an actual optimal experiment.

## Validation and next step

Four test-first RED/GREEN tests (affine-null basis, uncentered Gram, eigenvalue factor, exact schedule count and moments). Python3.12 NumPy1.26.4 threads1, pinned Ruff. Execute eth_contrast_envelope.py SCRATCH containing verified TS0012.npz; exact JSON replay and canonical QA separately recorded. Independent physical timing/calibration data still absent. Do not use training maxima as confidence bounds or tune on the reused test set. Next: determine whether finite-sample confidence can be established with genuinely independent calibration runs and empirically supported assumptions (including effective sample size, boundedness or tails); derive a task-specific prospective calibration protocol, and validate on a fresh acquisition if available. No further correspondence, production change or dependency.
