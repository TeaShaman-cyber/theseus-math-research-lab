# Scan covariance and baseline sensitivity (#270)

Source: Science DOI 10.1126/science.aek6411, supplement SHA256 ab7d7c15e86eaf2d7259ed420d2a2d21dd4952abedff3990ce3ecb4fa1c79da8, 42 pages, 2460012 bytes. S3.1, S3.3, S3.7, S14 (PDF p21), S15 (p22). Source recovery receipt issuecomment-7657025436; previous abstract counterexample issuecomment-7657105530. Use publisher URL https://www.science.org/doi/suppl/10.1126/science.aek6411/suppl_file/science.aek6411_sm.pdf ; no copy of PDF republished.

## Measurement protocol audit

S3.1 explains pulse averaging, electronic bias subtraction, waveform integration, and subtraction of the mean without-modulator scan. S3.3 describes Fig.4: subtract with/without-modulator signals, then subtract mean of first and last five delay points, integrate whole delay window. S3.7 says ten consecutive scans with 12 fs pump processed as described in S3, integrated as for Fig.4. S14 visibly has eleven plotted delays near -333 to +333 fs; actual acquisition grid/count, whether plot is downsampled, exact weights and whether the same ten-edge baseline was applied are unknown. S3.7 reports repeated-scan integrated signal (3.4 +/- 1.2)e-6 fs, noise-only 0 +/- 1.1e-6 fs, both mean +/- two SD. Authors transfer uncertainty to Fig.4B/S15 by sqrt(2) reduction for twice as dense delay sampling, assuming uncorrelated noise. The repeated-scan SD is direct empirical evidence; the transfer is conditional. Do not equate 2 SD with a deterministic bound or a standard error of the mean.

The original embedded S14 image is raster JPEG, 903x551; no vector trajectories. Read 11 upper/lower red error-bar caps manually in native pixel coordinates, estimate mean as midpoint and SD as total height/4, using y scales 67.2 px per 1e-8, zero rows209/451. Approximate delays from visible tick spacing, uniform trapezoidal rule (not asserted original rule). Raw arrays of 10 repeated scans cannot be uniquely recovered from overlapping lines. This is digitization, not access to original data. Script records pixels and reconstructed values.

Signal panel mean integral 3.43998e-6 fs vs published3.4e-6 fs. Noise-only panel -6.4484e-8 fs vs published0. Mean of ten edge points of signal panel is approximately3.408e-9, NOT zero; applying the ten-edge subtraction to the visible eleven-point curve gives integral1.16815e-6 fs. Thus the literal ten-edge subtraction of exactly these displayed eleven points cannot explain the displayed processed mean; possible different processing or unshown points, not proof of an experimental error. The previous synthetic 41/81 example was not an inferred actual protocol.

Assuming independence of the *plotted processed* marginal fluctuations, trapezoid SD inferred from caps is 4.7115e-7 fs (signal) and3.8104e-7 fs (noise), versus reported empirical SD6e-7 and5.5e-7 fs. Conditional on the grid, integrator and approximate marginals matching the authors' reported data, positive weighted off-diagonal covariance would account for the difference; other possible sources include digitization, integration protocol and rounding. Do not claim recovered covariance matrix. The published empirical SD is preferable to the naive diagonal estimate.

## Exact linear estimator identity

Let y be raw delay samples with arbitrary finite covariance Sigma. Let w be integration weights, W=sum(w), b baseline averaging weights summing to one. The estimator I=w^T(y-1*(b^T y))=(w-W*b)^T y, so its variance is c^T Sigma c for c=w-W*b. If the baseline is estimated from independent measurements rather than the same y, include their variance and cross covariance separately. For common additive offset c^T 1=0. For iid equal variance sigma^2, variance=sigma^2 ||c||^2; equal weights over N points and m same-scan edge samples give sigma^2 W^2 (1/m-1/N). This includes cancellation of shared errors as in #241, but is ordinary linear statistical algebra, not a transfer of an IEEE proof.

Conditional ratios for 11 to 21 points, same interval, same iid raw point variance and trapezoidal integration:
- no extra baseline in either: 0.7163504 (near1/sqrt2)
- none in first, ten edge samples in second: 0.7863975
- ten edge samples in both: 1.9790570 (inconsistent with interpreting S14 literally as noted above; mathematical control only)
- 4->8 edge samples: 0.6650622
- 10->20 edge samples: 0.5 (also a mathematical control, substantial signal contamination possible)
These are NOT corrected S15 error bars. They show why exact acquisition/processing protocol is necessary to infer the uncertainty transfer. Also include baseline contamination bias: if true signal is s, expected area after subtraction is w^T s-W*b^T s, not w^T s. Do not choose baseline points that include signal just to shrink variance.

## Alternative estimator: matched template with nuisance projection

For a fixed normalized delay-envelope s (w^T s=1), model raw y=A*s+B*1+C*t+noise, positive definite covariance Sigma. Choose c to minimize c^T Sigma c subject to c^T s=1, c^T 1=c^T t=0. With X=[s,1,t], c=Sigma^-1 X (X^T Sigma^-1 X)^-1 e1. Implementation uses Cholesky whitening and reduced QR, no explicit inverse, rejects rank deficiency. This is standard generalized least squares, not claimed novel; the experimental benefit and shape robustness are the research questions. For arbitrary actual normalized s_true, relative amplitude bias is c^T s_true-1.

Synthetic comparison only: 21 equidistant points same approximate S14 interval, 150 fs FWHM Gaussian nominal envelope normalized by trapezoid; iid and AR(1) covariances rho=.3,.7, unit variance. Baseline comparator trapezoidal ten-edge contrast normalized to nominal template response (fair unbiased comparison on that template), constant/linear baseline canceled by both due to symmetric grid. For each covariance compare SD and response on 9 test shapes (FWHM120/150/180 fs, shift -20/0/+20 fs). No fit to experiment nor measured noise correlation.
- iid: matched SD ratio .64763, response .83359..1.15399; integration response .96840..1.00675.
- rho .3: matched ratio .66621, response .82259..1.17067.
- rho .7: matched ratio .60958, response .76295..1.25544.
Negative result: variance improvement can be outweighed by model-dependent bias. Do not recommend substituting a fixed Gaussian estimator for their model-independent integral without validation. Next candidate: constrain worst-case response over experimentally justified envelope family, compare robust estimator against whole-window integration under measured covariance, include shape/systematic error explicitly. Needed from authors: actual scan grids, per-scan pre/post background-subtraction vectors, integration weights, whether edge sample count scales, acquisition averaging/noise model, FROG profiles. No need to allege mistake or request hardware access.

Repo Search variance_sum request scoped mathlib-probability returned INVALID_ARGUMENT runtime error, no result/ref; no formal claim. Previous #241 evidence retained; no new dependencies. Run scan_covariance.py and focused unittest discovery using NumPy2.4.0, single BLAS thread. Results in scan-covariance-result.json.
