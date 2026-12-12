# Witness subtraction: bounded signal leakage and nonstationarity

Continuation of #270, no optical stand required. Read-only existing
Grafana Windows CPU telemetry as a real correlated background proxy.
The workload is not a known noise-only process; no causal claim or
optical measurement inference. Previous pilot issuecomment-7659730447
used December 11 for training and December 12 for testing.
This new split is temporal, but Dec11/12 were already examined in the
pilot, so not entirely untouched evaluation days.

## Protocol

PromQL queries recorded in witness-telemetry-stats.json:
mean privileged and user CPU rates, 5min rate window, 120s query step.
December 5 00:00 through December 12 18:00 UTC, 3953 aligned finite
samples of 5581 scheduled timestamps. No interpolation. Group by UTC
day, exclude first 10min of each day, split contiguous segments into
nonoverlapping 21-sample blocks and discard incomplete tails at gaps.
Train Dec5–9 (106 blocks), evaluate Dec10–12 (71 blocks; counts25/21/25).
A block is 40min endpoint span, not a physical optical delay.
Use same normalized trapezoid-minus-edge contrast c as previous pilot:
endpoints .5/20, interiors1/20, subtract .1 at first and last five.
Apply to both series. Normalize block contrasts Y,X by raw training RMS.
Save only daily normalized aggregate sums n, YY=sum Y^2, XX=sum X^2,
XY=sum XY, and sums of Y,X. No raw telemetry or account IDs in repository.

## Mathematical control

Estimator residual e=Y-gX. For a known injected area A, if the reference
also contains an area ell*A, response is (1-g*ell)*A, independent of
shape provided the leakage bound applies to the actual contrast.
For |ell|<=L, relative response error <=|g|L. This is a deterministic
conditional bound, not an experimentally calibrated optical leakage bound.
For g>=0, constrain g<=delta/L (L=0 means no leakage cap).
Training least-squares gain is clip(XY/XX,0,delta/L), XX>0.
Empirical background MSE relative to raw:
  q(g) = 1 - 2*g*XY/YY + g^2*XX/YY.
If XX>0 and XY>0, q(g)<=1 iff 0<=g<=2*XY/XX; if XY<=0,
only zero nonnegative gain is safe (XX>0). If XX=0 no effect.
This depends on future cross moments, not established by training.
For a family of calibrated regimes, intersect these intervals.
For finite training groups, minimize max_j q_j(g) on the capped interval
by considering endpoints, each parabola's stationary point, and pairwise
intersections. This is exhaustive for continuous convex quadratics;
numerical implementation is not interval arithmetic.

Train-only pooled gain 1.02766785; pointwise comparator1.04124270.
All five training regimes allow cap .5; minimax over normalized daily
MSE also selects .5. Chosen L=.1, delta=.05; tighter delta=.025 gives
.25. Heldout aggregate RMS relative raw: full .482298, capped .648727,
tight .813433. Pointwise comparator .483218, so optimizing block domain
did not materially outperform pointwise here. Capped gain improved all
three heldout days (ratios .617727/.650547/.717420). These are descriptive
background contrast errors, not true optical uncertainty.
Daily aggregate moments reproduce all block ratios.

Independent adversarial leak signs per block: with B=|g| L |A|,
worst squared residual is (|e|+B)^2. Exact empirical RMS uses mean e^2,
mean |e|, B. For fixed |A|=.5 raw training block RMS, bound evaluated
on actual heldout background (not confidence interval for unseen days):
full .512007, cap .662171 relative raw background RMS. This deliberately
allows sign changes per block and is more conservative than constant
leakage across all blocks. For arbitrary unknown future errors, triangle
inequality is a simpler bound RMS(e)+B. No added signal to live telemetry.

## Synchronization negative control

Keep coefficients frozen; artificially shift only reference by 1,2,5
samples (2,4,10 min) earlier. Keep complete original target blocks whose
shifted reference timestamps all exist on the same UTC day; do not
interpolate. 68 eligible blocks for each shifted test, vs71 at lag0.
Normalize to raw target RMS of same eligible blocks in each case.

lag | full RMS ratio | capped RMS ratio | empirical safe gain upper
0 | .482298 | .648727 | 1.985021
2min | .594403 | .668994 | 1.725804
4min | .787018 | .753072 | 1.422140
10min | 1.333489 | 1.072405 | .153590

At 10min even .5 gain makes background worse. The upper bound .15359
is a retrospective diagnostic, NOT a trained deployment setting.
No guarantee of improvement for arbitrary changed reference correlation;
zero gain is the only universal nonnegative choice without a lower
bound on cross moment. A bounded signal-loss contract is separate from
a bounded background-error contract. Next candidate: select reference
gain on independent calibration regimes covering observed timing/covariance
uncertainty; abstain when reference alignment or calibration validity
is unverified. Do not select gain on test data and call it a holdout result.

## Evidence/reproduction

witness_telemetry.py independently replays gain selection, stress ratios
and independent-variable-sign leakage calculation from archived normalized
aggregate moments. Source acquisition and block extraction were executed
through read-only connector in chat; not a fully archived raw-data
pipeline. Query/time/aggregation protocol preserved; private source data
not persisted publicly. Float64 empirical comparisons, conditional
algebraic bounds; no Lean proof or new mathematical novelty claim.
No changes to live monitoring. Repo Search FOUND via gce-reserve
request 4aba9638740a43718fccc04830eb1e42, norm_inner_le_norm mathlib-analysis
lines453–458 at d13f23b723b8a846827a245b89c10fc7d3f11612.
