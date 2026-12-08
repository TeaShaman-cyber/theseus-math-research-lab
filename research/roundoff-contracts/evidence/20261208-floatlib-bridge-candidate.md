# FloatLib bridge candidate — #241

[Range guard registered run](https://github.com/TeaShaman-cyber/theseus-math-research-lab/actions/runs/48122876427):
PASS at main b840f1e94390b57fb3e101346897664f1506a73c, artifact 16195209964.
Probe SHA256 bfa1226a0d5ee5c2244730361bf535019ed6eb6dc77322e240aadeb440004cb8,
diagnostic SHA256 c2060d0bfa10da6d1ca784200387de01ffc59692db5f99c9a6f852487b321815.
Independent artifact readback confirms guardedAnalyze_sound and guardedEnclose_sound
use only propext, Classical.choice, Quot.sound. Lean 4.31.0 exit 0.
The exact same Std-only probe independently elaborated with Lean 4.36.0
(commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) in managed scratch, removed after success.

The new probe is an **unelaborated candidate**, not accepted proof. It pins
FloatLib cae852a3ad458573386ec4574c0a46960fb5ac30 and its manifest/toolchain,
using the existing main-only calculator and targeted Analysis.ExactRational build.
This module imports both Analysis.Rational and Analysis.StandardModel in its
dependency closure. No verifier/workflow logic changed except registering the
new probe choice. The previously accepted base is preserved as an exact frozen
prefix, verified by a deterministic hash test because the existing calculator
materializes one probe file. The old Std-only probe remains unchanged.
The new bridge uses finite Model values and conservative pre-round range guards,
proves local real-to-rational contracts by explicit coercions, and attempts to
instantiate guardedAnalyze_sound without assuming local error estimates.

Scope: a homogeneous IEEE descriptor, nearest-even Model operations on exact
rational literals, add/sub/mul, and exact same-word aliases. The gate named
cast is only an identity alias here, not narrowing/widening. General mixed-format
conversions, FMA, native hardware/compiler refinement, complex vendor kernels
and QE physical accuracy remain outside scope. A successful software-model
theorem would not prove the host FPU semantics. FloatLib TRUST.md explicitly
distinguishes its model and unchecked host execution. No external publication.

Acceptance requires actual FloatLib seed, exact registered calculator run,
diagnostic/axiom audit, and directed positive and negative controls. Local
engineering QA checks registry/prefix only, not the proof. No claim that
this candidate elaborates until that independent check is available.
