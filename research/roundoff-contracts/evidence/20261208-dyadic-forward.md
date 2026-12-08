# Exact dyadic forward evaluation — #241

Pilot20 benchmark and exact replay: [7530706298](https://github.com/TeaShaman-cyber/theseus-math-research-lab/issues/241#issuecomment-7530706298).
Pilot20 exact ball arithmetic: [7530686496](https://github.com/TeaShaman-cyber/theseus-math-research-lab/issues/241#issuecomment-7530686496).
Pilot21 prefix evaluation: [7530824615](https://github.com/TeaShaman-cyber/theseus-math-research-lab/issues/241#issuecomment-7530824615).
Pilot21 guarded analyzer equivalence: [7530872804](https://github.com/TeaShaman-cyber/theseus-math-research-lab/issues/241#issuecomment-7530872804).
All 3 exact extensions recovered by SHA256; standalone Std-only combined
source 2ff43f0fda310c41ad0eff7c64c8a40d3f159afe8a636c80c9cb4b0d5285779c
locally checked on Lean4.36.0, ordinary axiom inventories only.
Append them to the accepted FloatLib probe without changing its prefix,
imports, registry or verifier. Candidate source SHA256
ee509ae18ebe8067c9f3a505203850102df8e61c7d84f744030a62b12059fa55.
The projection theorem dguardedAnalyze_eq gives equality of the original
mixed-model guarded analyzer for dyadic input/parameter functions including
all rejection outcomes. Reverse coefficients and budgets remain Rat.
Safe/rejected range controls pass locally. Actual registered full-source
Lean execution is required. No equivalence to ulpRefine or adaptive
second pass yet. No proof of Python implementation, native execution,
or performance. Reference recursion can recompute subgraphs; array
materialization and checked input conversion remain engineering questions.
Reuse previous Repo Search evidence c48eff40be3e4188906faad416925245.
