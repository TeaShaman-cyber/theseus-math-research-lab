# Robust scan estimators: shape uncertainty and a lower-bound witness (#270)

Continuation of SCAN_COVARIANCE.md and issue #270. The Science supplement
(doi:10.1126/science.aek6411, S3.3, S3.7 and S14-S15) motivates the problem:
weak delay-dependent reflection, unknown shape and baseline subtraction.
The actual raw scans/covariance and exact integration protocol remain unknown.
All new experiments here are synthetic, NOT a reanalysis of S14/S15 or
an estimate of the actual CdO device's reflection. Reuse #241 signed dependency
bounds as inspiration, not a transfer of an IEEE theorem to statistics.

## Models and experiment

21 equidistant delays in [-1000/3,1000/3] fs, trapezoid weights w.
A signal shape s has discrete area w^T s=1. Three nonnegative test families:
Gaussian exp(-4 log(2) x^2), sech^2(2 acosh(sqrt(2)) x),
Lorentzian 1/(1+4 x^2), x=(t-shift)/FWHM. Normalize each on the observed
window (not the whole real axis). Nominal Gaussian FWHM150 fs, shift0.
Training width120/135/150/165/180 fs and shift -20/-10/0/10/20 fs, 25
shapes per family; dense numerical scan 61 widths x 41 shifts per family.
Shape/width ranges, number of points, affine background and AR(1) noise
are investigator-selected controls, not measured physical priors.
Fixed design covariance C_ij=(.3)^|i-j|; test the same weights with
rho=0,.3,.7. Positive definite unit-variance covariance in all cases.
Baseline: ten-edge background contrast from scan_covariance.py,
normalized by nominal Gaussian response for fair comparison, also retain
uncalibrated integration. Reject constant and linear background exactly.
For a normalized true shape p, relative bias of estimator c^T y is c^T p-1.
Variance is c^T C c. No assumption of Gaussian noise needed for MSE.
Optional relative RMSE scale illustration uses baseline SNR5.6 in each
scenario (borrowed from S14 only as a numerical scale, NOT actual S14 SNR
for this estimator or noise model).

Known prior art: robust matched filters (https://collaborate.princeton.edu/en/publications/robust-matched-filters/),
linearly constrained minimum variance estimation
(https://www.sciencedirect.com/science/article/abs/pii/S0165168419303457).
No novelty claim for constrained GLS, Cauchy-Schwarz, robust filtering,
or covariance precision matrices. Proposed contribution is the application,
explicit bias/noise tradeoff and auditable witnesses for this inverse problem.

## Finite shape constraints and an exact lower bound

Let X=[s,1,t/||t||_infty], impose X^T c=e1. Let P have rows p_j, D=P-1*s^T.
For tolerance delta, require |(D c)_j|<=delta for each training shape.
These inequalities also imply the bias bound on the convex hull of those
finite shapes, not automatically on a continuous parameter region.

Candidate family: minimize c^T(C+lambda D^T D/(M||s||^2))c under X^T c=e1,
where M=#rows. Reuse Cholesky/QR GLS. From a fixed 202-element grid
(lambda=0 and geomspace(.01,1e8,201)), choose the least actual variance
among feasible candidates. Not a global constrained QP optimum; no grid
candidate is not proof of infeasibility.

For ANY mu in R^3 and a in R^M, set z=X mu+D^T a. For every feasible c:
    c^T z = mu_0 + a^T D c >= mu_0-delta||a||_1.
Cauchy-Schwarz in the C inner product gives, if z != 0,
    sqrt(c^T C c) >= max(0,mu_0-delta||a||_1)/sqrt(z^T C^-1 z).
This bound requires no optimality claim about the candidate solver.
Generate candidate witnesses from penalized stationarity:
a=-lambda*D c_lambda/(M||s||^2), estimate mu by least squares;
test the inequality using the actual explicit z, not presumed stationarity.
Choose best bound over same finite lambda grid.

Exact arithmetic witness check: frozen binary64 sampled shapes, grid,
baseline weights, mu and a interpreted as exact rationals. Use exact
rho=3/10, delta=3/100 or 1/100, and scale t/max(abs(t)) in rational arithmetic.
The AR(1) precision quadratic is
    (z_0^2+z_last^2+(1+rho^2)*sum(z_inner^2)
      -2*rho*sum(z_i*z_(i+1)))/(1-rho^2).
Compare lower squared ratio to exact rational baseline variance. Save
the witness, exact Fraction ratio squared and a conservative threshold
(floored to hundredths and verified). Not an interval certificate for
analytic Gaussian/sech/Lorentzian values or physical uncertainty; not
a formal Lean proof. The mathematical identity extends to exact real
shapes, but the reported numeric threshold is certified only for frozen
rational samples. The exact arithmetic check does not require the float
solver to be optimal. All source arrays are in robust-scan-result.json.

At design rho=.3, relative SD compared to calibrated integration:

family/delta | exact lower threshold | candidate SD | dense max family bias
Gaussian 3% | .89 | .95873 | .028714
Gaussian 1% | 1.04 | 1.10233 | .009976
Gaussian+sech2 3% | 1.21 | 1.36077 | .029947
Gaussian+sech2 1% | 1.57 | 1.80771 | .009821
all three 3% | 6.08 | 11.72605 | .029923
all three 1% | 18.88 | no candidate on grid | n/a

All six rational thresholds verified; approximate bound for all three
3% is 6.08751884, conservative exact threshold 6.08, not 6.09. These are
bounds for every linear estimator with exact nominal response, affine
nuisance rejection and stated finite shape constraints under this
specific covariance. They are NOT claims about nonlinear estimators,
different sampling/experimental protocols or all physical pulse shapes.
Strong negative result: the broad-family noise penalty cannot be
dismissed as a bad choice of regularization. However the size of the
penalty depends on the admitted shape family and covariance.

Gaussian-only 3% candidate retains modest SD improvement of 6.19%,
4.13%,2.82% at rho0,.3,.7, with fixed weights. Dense Gaussian bias2.87%
vs integral3.16%. Held-out shape families: sech2 bias10.65%, Lorentz
32.08%, compared with integration10.26%,31.21%. Nominal filter's
Gaussian bias17.74% despite 33.38% noise reduction at rho=.3. At baseline
SNR5.6 illustrative Gaussian worst RMSE: integral18.13%, nominal21.36%,
Gaussian-only3% candidate17.36%. No universal improvement claimed.
Broad-family constraints make the candidate substantially worse at low SNR.

## Support-only alternative and identifiability

Without any shape restriction, exact area response for every nonnegative
normalized vector requires c_i=w_i (test each normalized point mass).
This contradicts c^T 1=0 for positive w; cannot estimate arbitrary
signal area separately from unknown constant background.

If signal support J is known, impose c_J=w_J and c^T [1,t]=0.
Solve the remaining equality-constrained positive-definite quadratic on
the outside indices (Schur complement / linear solves). For normalized
nonnegative p whose area outside J is <=eta, exact algebra gives
    |c^T p-1| <= eta * max_(i outside J) |c_i/w_i-1|.
No assumed pulse shape needed, but a justified tail-mass bound is needed.
If eta=0 the area response is exact on all supported shapes. For central
11 points (radius166.67fs), design rho=.3, SD ratio .97780 vs calibrated
integration, tail multiplier3.47387; dense Gaussian max tail mass .019264,
actual bias .04689, sech2 .12289, Lorentz .33221. Wider support reduces
Gaussian bias but raises noise, as expected. Not an improvement across
the full family; publish negative controls. Need measured off-overlap
tail constraints or a separate background acquisition for robust
improvement. Unknown broad tails should not be hidden by choosing only
favorable Gaussian test cases.

## Reproduction and evidence

NumPy2.4.0, single BLAS thread. Run robust_scan.py and focused unittest
discovery. No new dependencies. Result includes 6 dual witnesses,
all shape samples, filter weights, dense bias/SD/RMSE screens and support
tail bounds. Exact Fraction certificate on frozen arrays can be checked
without recomputing a penalty-grid solution. No claim about analytic
continuum extrema; dense grids are numerical screens.

Repo Search scoped orthogonalProjection query
d5b358b58fb7414b8953b819c0413a4b FOUND via gce-reserve, Mathlib/Analysis/
InnerProductSpace/Projection/Basic.lean122-127,326-330 at
d13f23b723b8a846827a245b89c10fc7d3f11612, unbound lexical fragments.
Reuse prior norm_inner_le_norm statement. No new kernel-checked theorem.
No infrastructure repair or mutation outside this research branch.
Next physical task: quantify FROG-based admissible delay envelope and
calibrated background/tail measurements, before deciding whether estimator
design or dispersive temporal-response sensitivity provides stronger
experimental value. No external outreach.
