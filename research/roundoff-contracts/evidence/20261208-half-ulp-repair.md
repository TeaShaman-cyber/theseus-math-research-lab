# Half-ULP candidate correction — #241

First registered execution 48146847838 at 2c9b290f4d569cf012c70d49708e7f3607193ae0
failed after exact cache/preflight PASS. Artifact 16209450832 independently read,
probe SHA256 2221c35d787fbd9d61b9de6e1a5b6ecc431b172cae27e27c8c08ffc1714050b6,
diagnostic SHA256 0be898e41054ec8ad41d29d1fdb21420e212a3ee1e6d5ee69880a3221ae8835d.
Lean exit1. Errors isolated to halfUlp_binade and word_halfUlp:
ambiguous bpow, matching zero ULP at fexpOf, Nat/Int precision
normalization, local rational let alias in cast. Remaining global proof
elaborates only conditional on those erroneous declarations, not acceptance.
Correction uses qualified Flocq bpow_binaryRadix, previously available
ulpAt_eq_of_abs_lt_minNormalAt for zero, explicit precision casts and
monotone subtraction, and typed local alias. No theorem statement,
executable algorithm, prior accepted theorem or dependency changes.
Registered re-execution required.
Independent directed binade counterexample in #241 comment 7529279847:
dynamic forward recomputation gives 25% tighter bound than fixed in a
scalar chain near 1. Thus the near-equality on Pilot16 complex benchmark
is not general. Both bounds valid; exact addition of zero could tighten
both. Adaptive recomputation is a hypothesis.
