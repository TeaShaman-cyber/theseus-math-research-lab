# Original complex distributive rewrite certificate — #241

Previous constructive IEEE theorem accepted: [run 48131377101](https://github.com/TeaShaman-cyber/theseus-math-research-lab/actions/runs/48131377101),
[receipt](https://github.com/TeaShaman-cyber/theseus-math-research-lab/issues/241#issuecomment-7527078616).
Append-only candidate, exact previous accepted source is unchanged.
42-node scalar graph and exact ideal real/imag equality from locally checked
[extension](https://github.com/TeaShaman-cyber/theseus-math-research-lab/issues/241#issuecomment-7527027018).
complexPilot_ieee specializes rewrite_eval_sound twice and sums the resulting
component bounds to obtain a complex L1 certificate and comparison with
the sum of the two independent budgets. Both guards must succeed.
Shared p=b*c and explicit unfused scalar operations are graph choices,
not native compiler/Fortran correspondence. No FMA or physical claims.
Directed binary64 model control a=2^53, b=c=z=s=1 on real axis expects
left-right=-2, with strict certificate improvement. Std-only evaluator
and certificate control checked locally on Lean4.36; actual FloatLib
composition and Model controls await registered execution.
Candidate SHA256 c4b1177ba1a580feda38b0b35167e0e73d24118c54fc96c55444610f2501b57d.

Independent numerical screen: [source and replay](https://github.com/TeaShaman-cyber/theseus-math-research-lab/issues/241#issuecomment-7527230016)
SHA256 599cc7c5722f8493a1b66425611f6814fa84ac963979100baec7f4f0f20f5cc9,
exact recovery verified. 240 boxes / 960 checks, repeated point cases,
647 nonzero differences, all boxes strict contraction vs same unsigned
baseline; no sample violation, max actual/bound 0.369. Python implementation
not formally equivalent to Lean; no comparison against FloatLib roundoff
tactic yet. Initial coarse dyadic sample was mostly exact, corrected by
full-width significands. No new toolchain, dependencies, checker or registry.
