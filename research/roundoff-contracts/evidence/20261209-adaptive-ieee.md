# Adaptive IEEE local budgets — #241

Prior registered dispatch and timing accepted in runs 48168710092 and
48170299631. Pilot25 nested-ball and adaptive oracle soundness recovered
exactly from comments 7532424820, 7532462276 and 7532490583.
The new adaptiveRefine_sound candidate uses the original conservative
range guard and coefficient balls, retains the independently sound
ulpBeta as a cap, and computes new budgets from refined pre-round balls.
Both unrestricted and one-level policies check the strict binade
threshold before using the existing word_halfUlp theorem. The proposed
result gives the same finiteness and error guarantees, and both budgets
no larger than the fixed ulpRefine budgets, with unchanged premises.
No selective/full equivalence claim yet. Three executable controls:
alias zero under both policies and overflow rejection.

Independent exact Fraction experiment 7532700064: 280 complex cases,
1792 boundary cases, selective one-level budget vectors equal full
one-level; actual native binary64 center observations covered; all
signed/independent bounds nonincreasing. Full unrestricted policy gives
a tighter signed bound in 36 complex cases. Selective visits 880/11760
and 3787/7168 nodes; stage-only timing, not whole analyzer. Keep both
policies. No claim of performance of the recursive Lean candidate.
Repo Search evidence reused from Pilot25 (907be0d2f3a243d0a76f70836eab3269).
Registered full-source proof acceptance required.
Candidate SHA256 e3581ef8d6e97fa1a2a390f3b5028bce8a3f3f54833e024b9113c6bc923d029f.
