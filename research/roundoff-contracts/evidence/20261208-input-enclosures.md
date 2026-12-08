# Input-only interval analyzer, #241

[Registered Pilot 8 run](https://github.com/TeaShaman-cyber/theseus-math-research-lab/actions/runs/48113519084):
PASS, Lean 4.31.0, exact probe bfe79caf065e8bb23d02f1020cdd2cd4043fb5b5339777c4c8cfcb8d3b2d14fc.
Diagnostic SHA-256 4a8bf556f50f3ac7358d6e26738b421f899691aaad6eadf42b82e4cf8a7d5c06,
independently downloaded and checked, ordinary axioms only.

[New Pilot 9 source and local replay](https://github.com/TeaShaman-cyber/theseus-math-research-lab/issues/241#issuecomment-7524644122).
Append-only extension of previous declarations (except namespace closing delimiter).
Probe SHA-256 d22ef4780a4ea1caf2b56b808abcf381258cc072b73c5d3d9bb0f6dcc5364fcd.
Local Lean 4.28.0 exit 0, no sorryAx. Executable reference controls separately
replayed from Trial.lean; no new verifier, dependencies, imports or registry.

analyze_sound: exact rational reference analyzer from ranked arithmetic graph,
ideal input boxes only, nonnegative per-node rounding parameters and a linear
root functional. For any ideal and realized arithmetic values satisfying the
specified local mixed-error model, the calculated signed/interval budget
bounds the functional and does not exceed the calculated independent budget.
No prior complete trace, manually supplied node radii, intermediate value
enclosures or local residual budgets are required. IEEE semantics, finiteness
guards, general real lifting, optimized implementation and physical response
remain outside this conditional result. Registered execution of the new source
remains pending until exact receipt and diagnostics have been checked.
