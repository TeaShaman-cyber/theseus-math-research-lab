# FloatLib import portability repair (#241)

First registered execution [48126096759](https://github.com/TeaShaman-cyber/theseus-math-research-lab/actions/runs/48126096759)
failed on exact candidate c1aa5fe810e00681c2e5a079d98b7dff908b81ee7a03182e0cbd9e64168e4ac0.
Artifact 16197552070 independently checked; exact cache hit, preflight PASS,
LEAN_REJECTED exit 1, diagnostic SHA256 c3fc4cd2a1e8dd3b823b71c90af51a8d323282b4935c9a3c21e883ab278bff67.
literal_contract/add_contract/sub_contract/mul_contract printed only standard
axioms, but the complete probe failed. No acceptance of the global theorem.

Evidenced causes: Mathlib's notation tokenizes unspaced comparisons such as
j<i as initial-segment notation. Broader imported simp lemmas simplify
a rewrite equality to True in encl_outward and discharge the reflexivity
goal before a trailing tactic in ranked_contraction_computed. Repair:
comparison whitespace, targeted simp on the enclosure premise and target,
and optional final reflexivity tactic. No theorem statement weakened,
no assumptions added, no verifier/registry change. The original accepted
Std-only source remains unchanged; deterministic test compares the exact
frozen base against only the documented normalization. The normalized base
also elaborates in standalone Lean 4.36.0. Full FloatLib execution required
to check this candidate, including all axiom inventories.

New probe SHA256 cdebe77ebf2e622edff9365a54787909e04211b825221e39e8ae0fd520259f02.
Separate generic evaluator proof from [Pilot 12](https://github.com/TeaShaman-cyber/theseus-math-research-lab/issues/241#issuecomment-7526346996)
remains a local checked extension for the next step, not bundled into this repair.
