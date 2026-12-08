# Half-ULP refinement candidate — #241

Pilot16 registered exact refinement accepted: run 48144041019,
artifact 16206642675, source 27ee30deb1999b1b412fcc3dddc9ea54dbc2a8f263dcf5fd9c5e722408187514,
diagnostic b3c119ca42fc737617e2d69065a1a975095cb2dc7c995f08b5044229670b26c6.
Exit0, 60 ordinary axiom inventories verified. See #241 comment 7529064255.

Append-only candidate: recover upperBinade from #241 comment 7528753356
(local Lean proof), use strict |t|<2^k to bound halfUlpAt by
2^max(k-p,eminSub)/2, including zero and subnormal spacing. Reuse
FloatLib's existing magnitude, ulp and roundoff lemmas in the already
pinned dependency closure. No new import/build target. The checked
rational exponent estimator falls back to the exact-refinement budget
if its strict cap test fails. For each in-prefix node take min of the
old exact-refined budget and new valid half-ULP bound. Original range
guard and coefficient balls remain fixed. The proposed ulpRefine_sound
proves finiteness, both signed inequalities and nonincrease of both
budgets relative to exactRefine. Local IEEE residual bridge and global
composition still require registered Lean execution. Controls include
binade boundary, subnormal, overflow rejection, alias zero, complex
witness strict improvement. No actual roundoff tactic benchmark or
Sterbenz Model zero residual integration. No native hardware claims.
Probe SHA256 2221c35d787fbd9d61b9de6e1a5b6ecc431b172cae27e27c8c08ffc1714050b6.
