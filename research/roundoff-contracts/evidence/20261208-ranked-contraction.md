# Ranked arithmetic contraction, issue #241

Candidate: `lean-calculator/probes/ranked-arithmetic-contraction.lean`.
SHA-256: `bfe79caf065e8bb23d02f1020cdd2cd4043fb5b5339777c4c8cfcb8d3b2d14fc`.

Local Lean 4.28.0 (7e01a1bf5c70fc6167d49c345d3bf80596e9a79b):
successful replay, ordinary printed axiom inventory only.
[Exact source and receipt](https://github.com/TeaShaman-cyber/theseus-math-research-lab/issues/241#issuecomment-7522570892).
[Earlier independent model-assisted statement audit](https://github.com/TeaShaman-cyber/theseus-math-research-lab/issues/241#issuecomment-7522256817).

The existing cdclean source/cache is only a pinned Lean 4.31.0
execution environment, following the standalone Session Search probe.
The candidate imports Std, not CDCLean; no mathematical dependency on
CDCLean or claim of statement identity. No runner/verifier change.
Registered execution remains pending and distinct from local replay
and deterministic engineering QA. Scientific release is not authorized by
this registration.

The target is arithmetic_contraction over Rat: a terminating ranked sweep
preserves the residual identity, matches interval coefficients and bounds the
linear output functional by a computed independent baseline. Hypotheses include
ranked gate semantics, value enclosures and local residual bounds. IEEE
instantiation, generation of the value enclosures, executable Python
correspondence and real QE physical acceptance remain unproved. The list-based
reference algorithm has no claimed linear-time implementation guarantee.
