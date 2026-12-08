# IEEE Model acceptance and constructive evaluation candidate (#241)

Registered FloatLib run [48127606875](https://github.com/TeaShaman-cyber/theseus-math-research-lab/actions/runs/48127606875)
SUCCESS at b89553d3a935dd03dab3da1cbdd758d9305df283. Artifact 16198910589
independently downloaded and checked, probe SHA256
cdebe77ebf2e622edff9365a54787909e04211b825221e39e8ae0fd520259f02,
diagnostic SHA256 2687f77d9ba707933fa017486aaac7c7832e1972e9a5c33e1802e4e9a24f1df1.
Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), FloatLib
cae852a3ad458573386ec4574c0a46960fb5ac30, exact cache hit, preflight PASS,
elaboration PASS, exit 0. All 42 printed axiom inventories checked,
only propext, Classical.choice, Quot.sound. In particular
guarded_ieee_sound discharges the previously assumed local error model
using actual FloatLib Model operations, with valid finite rank, ideal
and word-step equations, literal enclosures, IEEE descriptor and range
guard. Not native hardware semantics, FMA, mixed formats or QE accuracy.

New append-only candidate (not yet elaborated with FloatLib):
evalPrefix and idealEval from [Pilot 12](https://github.com/TeaShaman-cyber/theseus-math-research-lab/issues/241#issuecomment-7526346996)
(local Lean PASS), normalized comparison whitespace for Mathlib.
wordStep_local and wordEval_semantics instantiate generic finite
prefix evaluation. guarded_eval_sound obtains the global certificate
without supplied ideal or realized intermediate traces; rewrite_eval_sound
specializes to two output nodes whose ideal rational values agree.
Remaining premises: ranked graph, rational literal input enclosures,
IEEE descriptor, successful guard, root indices in range, exact ideal
equality for rewrite theorem. Cast is same-format word alias.
Computational #guard controls check actual FloatLib binary64 shared
intermediate, identical-node cancellation, overflow rejection and an explicit IEEE 3-exponent/2-fraction-bit
underflow-to-zero. These controls are not yet executed at candidate stage.
No verifier, registry, imports or previous theorem changes.
Source SHA256 96d832c9d1f238dcc3f92f87c2e16bdc52969f56b061ecbcec76959922cc0ae1.

Descriptor audit: FloatLib Catalog.lean L207 defines e3m2 as finite 3 2
(OCP finite-only); Definition.lean L183 defines ieee 3 2 with IEEE encoding.
Use the latter to match the independent tiny-format oracle.
