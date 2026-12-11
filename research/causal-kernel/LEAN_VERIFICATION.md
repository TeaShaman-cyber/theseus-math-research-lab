# Hosted Lean verification of discounted sketch bounds (#266)

Owner requested formal theorem checking through hosted CI, with no Lean compiler on the shared exe.dev machine. The existing pinned-cache mathlib calculator is intentionally main-only. For this first exact rational algebra layer, reuse the existing standalone Lean workflow on the research branch; do not weaken the main-only boundary. The branch adds one registered probe to that workflow. No new runner, dependency, source pin change or local toolchain installation.

## Checked scope

`lean-calculator/probes/causal-sketch-loss.lean`, successful source commit 2161320d3de0630e6874044fed37af6d716cb285, SHA256 72e90dd8438d25622f9257e181cb2cc7d2b485883fbca66e7c64a8473d7e9725. Exact domain Rat, arbitrary query type Q. The model defines exact and compressed discounted histories independently, with explicit per-step loss subtraction. The seven checked theorems are:

- difference_eq_history: exact minus compressed equals discounted history of losses.
- loss_budget: given a nonnegative decay and each local scalar loss between zero and delta_n * scale(q), the accumulated loss is between zero and discounted delta history times scale(q), by induction for arbitrary n and q.
- gram_evaluation_budget: combines the two preceding statements for the exact and compressed histories.
- signed_channel_bounds: subtracting nonnegative channel enclosures yields a signed numerator enclosure (the algebra also holds without nonnegative endpoints).
- quotient_interval: signed numerator and positive denominator intervals imply the min/max of endpoint ratios, including negative numerators. No assumption of numerator positivity.
- midpoint_radius: every point in an interval differs from its midpoint by at most half the width in either direction.
- tail_budget: if k < ell and ell*rho <= k*rho + tail, then rho <= tail/(ell-k).

These are exact rational algebra theorems, not a formalization of arbitrary real/complex matrices. The local spectral loss bound, nonnegativity of the decay, positivity of denominator lower endpoint and trace inequality are explicit premises where needed. In particular SVD, Loewner ordering of Gram matrices, the spectral decomposition leading to the local loss, the FD trace bound's matrix hypotheses, weighted channel accumulation, and floating-point roundoff are not yet fully formalized. The previous mathematical argument extends to real arithmetic, but this receipt does not certify that extension. No claim about physical noise or trained models. Midpoint worst-case radius proven; minimax optimality itself not proved in this file.

## Runner evidence

- First candidate e6b12be47eb3bc50d73a8b510b073ed1007e5638: [run 48849777220](https://github.com/TeaShaman-cyber/theseus-math-research-lab/actions/runs/48849777220), LEAN_REJECTED, FAIL. Missing base-case simplification and wrong Lean API lemma/transitivity elaboration, not mathematical disproof. Preserve original receipt evidence/lean-48849777220.json. Four declarations' axiom inventories contained only standard axioms, three contained sorryAx due to elaboration errors; do not accept this run. Initial workflow registration also broke the existing rate-limited probe's source contract; corrected by a separate case arm, preserving old paths.
- Corrected candidate 2161320d3de0630e6874044fed37af6d716cb285: [run 48850055023](https://github.com/TeaShaman-cyber/theseus-math-research-lab/actions/runs/48850055023), completed SUCCESS, ELABORATES, PASS, rc=0. Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Downloaded exact run artifact, checked probe SHA256 against source and parsed all seven theorem axiom inventories. Each only propext, Classical.choice, Quot.sound; no sorryAx, no additional assumptions. Preserve original receipt evidence/lean-48850055023.json. Its legacy generic metadata says import Init only; actual source uses import Std from the pinned Lean distribution, no external Lake project or mathlib. This stale descriptive string is not a dependency measurement. Actual compiler diagnostics and source identity govern.
- Repo Search request 223da3c45bc64fe7887eab1f1bc8cb5e: mathlib-analysis, DEGRADED, one searched/zero unavailable scoped corpus; unbound div_le_iff₀ usages in Normed/Group/Hom.lean 206–216 and Complex/UpperHalfPlane/Metric.lean 228–230, mathlib source d13f23b723b8a846827a245b89c10fc7d3f11612. Prior matrix order and Cauchy-Schwarz evidence from ADAPTIVE_SKETCH.md and PROJECTION.md reused. No new graph certification. Verified exact Rat lemma signatures from Lean core v4.33.1 source, and used existing ranked-arithmetic-contraction donor proof style.

Future step: register a narrow mathlib candidate on its normal reviewed main route for real/complex Gram and spectral-local-loss premises; keep separate formal theorem statements, hypotheses, successful CI/axiom evidence, empirical numeric results and scientific publication review. Existing branch workflow registration is engineering/mixed if promoted; no merge claimed. Scientific acceptance here limited to seven exact checked statements.

Reproduce:
gh workflow run lean-livestore-model.yml --ref research/266-causal-kernel -f probe=causal-sketch-loss
Use exact source SHA for archival comparisons, not a mutable branch name alone.
