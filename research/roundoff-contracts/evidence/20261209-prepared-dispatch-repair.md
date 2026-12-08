# Repair checked selective dispatcher proof — #241

Registered run 48181633049 rejected exact probe
973749f38cf5b9c036e52741a9f294f823cbfa718d25838f4c52df9442643fde,
artifact 16225144856, diagnostic
02d1702ca5af34bd550e5b3239614a191584b8641b5bebdffe8b79d2e2f9710f.
Three errors: heartbeat timeout from speculative exact/reduction in
ieeeBeta_nonneg; local let abbreviations not unfolded in congruence;
ambiguous Nat array index type. Replace speculative tactic with
explicit gate cases, unfold abbreviations at the equalities, and
annotate index. No theorem statement or algorithm change.
Corrected candidate SHA256 c71544b8cee54758062adf536ef25ddedb6cfb1afeaf18c56e1b5c705208152f. Registered acceptance required.
