# Calibration transfer and abstention: a negative result and a mixture invariant

Continuation of #270 and WITNESS_TELEMETRY.md. Goal: determine when
witness subtraction can safely be weakened or disabled using prior
signal-free calibration, rather than assuming a known future covariance.
This is a background-proxy experiment on existing Grafana CPU telemetry,
not an optical experiment or proof of physical noise separation.

## Protocol and coverage

New retrospective period Nov25-Dec4 2026 UTC, same two Windows CPU
rate queries, 120s step, 300s rate window. The first wide query returned
fractional timestamps with different offsets for the two channels
(1487 rows each, zero exact timestamp intersection); cause not
established. Smaller date windows recovered exact-grid results for
Nov29-Dec1 and Dec2-4 (982 and 428 points per channel). Nov25-28 returned
77 off-grid points per channel, all excluded. No rounding, interpolation
or presumed synchronization. 1410 aligned finite timestamps retained
(out of 7200 scheduled); 10 common-coverage contiguous segments with
same-day witnesses for lags 0,1,2,5 samples. Four complete groups,
16 calibration and 16 evaluation blocks; too few for inferential claims.
Secondary repeat on already inspected Dec5-12 18:00 period:
3953 aligned points, 23 segments, ten groups, 40+40 blocks.
This is not a new independent validation sample.

Freeze protocol before inspecting the new results: same 21-point
trapezoid-minus-ten-edge contrast, block stride29 samples, eight
omitted grid positions between blocks. This separates rate-window
supports even with maximum artificial witness lag of five samples.
Each group comprises four chronological calibration blocks (two
subgroups of two) followed by four evaluation blocks. Discard incomplete
groups and never bridge gaps or UTC days. Each block spans 40min;
this is not the physical femtosecond delay axis. Use identical eligible
target blocks across lag scenarios. Normalize both channels by pooled
calibration raw RMS for reporting; gains/ratios invariant to this common
scale, which is not used as predictive information. All methods use
only preceding calibration moments for gain selection. Actual background
proxy is available offline; in an optical application calibration must
independently exclude the useful signal. No live telemetry injection.

Fixed comparator gain .5 (prior conditional 10% reference leakage,
5% signal loss budget). Local fit uses pooled calibration XY/XX clipped
to [0,.5]. Rectangle guard takes lower a=min(mean XY) and upper
b=max(mean XX) across the two calibration subgroups. Gain
g=min(.5,max(0,a/b)) for b>0, otherwise zero. If next regime actually
satisfies E[XY]>=a and E[X^2]<=b, the MSE difference is at most
g^2*b-2*g*a<=0. Empirical calibration extrema are NOT confidence
bounds or a certificate that the future satisfies the premise.

Evaluate fixed lags 0/1/2/5, and abrupt change from aligned calibration
to lag5 evaluation, with no notification to the estimator. This
models an unobserved timing change, not an actual timestamp defect.
Aggregate RMS relative to unfiltered same target blocks; report counts
of worsening groups and active gains separately. No statistical
independence claim, no standard errors from individual rate samples.

New period, lag in minutes (calibration->evaluation):
0->0: fixed .525518, local .534869, rectangle .998854
2->2: fixed .645788, local .686392, rectangle .999346
4->4: fixed .885961, local .840973, rectangle .999556
10->10: fixed 1.217750, local .976847, rectangle .999529
0->10: fixed 1.217750, local 1.212492, rectangle .999466
Rectangle abstains on 2/4 aligned groups and 3/4 lag10 groups.
Even its abrupt-change case worsens 1/4 groups. Secondary aligned
fixed .630694, local .642728, rectangle .910184; abrupt change
rectangle .997663, worse 4/10. Tiny aggregate gains can mask harms.
The original conservative guard gives up most of the useful reduction.

## Stronger algebraic invariant: preserve the dependence between moments

Let U=E[X^2]>=0, V=E[XY], Y2=E[Y^2], all uncentered second moments
of the block contrasts. For g>=0, difference of background MSE is
    D(g)=g^2 U-2g V.
If U>0, set r=V/U. Nonworsening is equivalent to g<=2r for positive
gain. U=0 implies V=0 by Cauchy-Schwarz, so it supplies no constraint.
For a family of regimes with at least one U_i>0, set
    r_* = min_{i:U_i>0} V_i/U_i.
Choose g=min(cap,max(0,r_*)). Whenever V>=r_* U in the actual future
regime and r_*>0, D(g)<=-g*r_* U<=0. For r_*<=0, g=0.
Combined with cap=delta/L this also bounds relative signal response
error by delta under the independent leakage premise |ell|<=L.

**Mixture invariant.** If the future second-moment matrix belongs to
the nonnegative conic hull of the calibration regime moment matrices,
V=sum a_i V_i, U=sum a_i U_i, a_i>=0. Every V_i>=r_* U_i, including
zero-reference regimes. Thus V>=r_* U, regardless of mixture
proportions or a common scaling of individual second moments.
The ratio r is a reference-energy-weighted average of informative
r_i. This is stronger than separately bounding U and V by calibration
extrema. Example: two regimes (U,V)=(1,1),(100,100). Rectangle gain
.01 vs ratio gain .5 under cap .5; both are valid under their respective
premises, but the ratio premise holds for all nonnegative mixtures,
even when the scale changes. These are exact real-algebra identities,
not confidence statements from estimated moments; no new Lean proof.
The conic assumption is substantive, cannot be certified just from
past observations, and is not implied by a similar noise spectrum.

**Impossibility:** no strictly positive nonnegative gain based solely
on past observations guarantees future nonworsening across unrestricted
regime change. Fix any past leading to g>0; admissible future
X,Y with V=0 and U>0 gives D=g^2 U>0. More generally, if any chosen
nonzero gain of either sign is allowed, uncorrelated future X and Y
still worsens MSE. Zero subtraction is the only universal safeguard
in this scalar linear family. This does not exclude useful guarantees
under additional assumptions or independently measured calibration.
Signal preservation is not equivalent to noise reduction.

## Exploratory ratio-guard comparison on the same extracted data

After seeing the rectangle-guard outcome, derived and tested ratio
guard. This is exploratory reuse, not a heldout test of this new method.
New period relative RMS:
0->0 .981960, 2->2 .999346, 4->4 .999556, 10->10 .999428,
0->10 1.003308 (1/4 worsens). Ratio premise holds 4/4 aligned,
3/4 lag2, 4/4 lag4, 4/4 lag10, 2/4 abrupt.
Secondary: .854334, .773161, .902676, .999099, 1.013084 respectively.
Secondary abrupt worsens 4/10. The ratio premise holds in 7/10 aligned
and 6/10 abrupt. No empirical counterexample to the conditional
inequality, but the transfer premise is not always satisfied.
No universal improvement claim. The first comparison uses a tiny
number of new groups, and the second uses previously seen telemetry.
A useful practical direction is independent calibration of the
physical nuisance path and its uncertainty; a blind adaptive filter
cannot certify unobserved regime switches. Avoid making this telemetry
exercise a replacement for the optical research goal.

## Reproduction and limits

witness-guard-stats.json and witness-guard-secondary.json contain
normalized aggregate subgroup/evaluation moments only, not raw samples,
account IDs or individual timestamps. witness_guard.py replays all
previous comparisons and produces witness-guard-result.json; tests
include exact rational mixture example, zero reference, negative
correlation, scale mismatch and unobserved regime change. Raw-data
retrieval/block extraction was executed via read-only Grafana connector
in chat; aggregate replay is reproducible, not a full raw-data package.
Float64 empirical evaluation, no interval certification. No live
monitoring change, no stand access, no outreach. Repo Search FOUND via
gce-reserve request 0ef64eebebce4863aea537699cfbde45, Cauchy-Schwarz
norm_inner_le_norm Mathlib/Analysis/InnerProductSpace/Basic.lean
453-458 at d13f23b723b8a846827a245b89c10fc7d3f11612.
