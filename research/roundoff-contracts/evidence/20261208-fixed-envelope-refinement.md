# Fixed-envelope local refinement — #241

Pilot 15's half-ULP and Sterbenz experiment is reproduced in
[7528041111](https://github.com/TeaShaman-cyber/theseus-math-research-lab/issues/241#issuecomment-7528041111).
Do not conflate its dynamically recomputed forward balls with the present
fixed-envelope theorem. Exact rational Sterbenz endpoint premises and
monotonicity of both signed and independent budgets at fixed coefficient
balls passed local Lean 4.36.0, source hashes and recovery receipts:
[7528074311](https://github.com/TeaShaman-cyber/theseus-math-research-lab/issues/241#issuecomment-7528074311)
and [7528488853](https://github.com/TeaShaman-cyber/theseus-math-research-lab/issues/241#issuecomment-7528488853).
No new dependency/cache target is required for these proofs.
The new concrete IEEE candidate specializes the fixed-envelope refinement:
exact local residual of a point rational literal, zero for same-word alias,
otherwise the previous local budget. Take the minimum of old and new valid
budgets. The previous range guard, forward enclosures and coefficient balls
remain unchanged. Intended result: all Model words finite, signed bounds
sound, signed <= independent, both <= corresponding previous budgets.
Two executable controls: exact literal + same-word alias (zero budget)
and the 42-node complex real-axis nontrivial witness.
The full IEEE candidate and its controls require registered Lean execution;
local proofs alone do not accept it. No formal integration of half-ULP or
Sterbenz Model exactness yet, and no direct roundoff tactic benchmark.
Prior accepted probe is preserved byte for byte. No imports, registry,
verifier, native QE or production changes.
