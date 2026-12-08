# Prepared selective IEEE tables — #241

Accepted selective IEEE reference in run 48178194751 attempt2, artifact
16225077705, probe 013f6ad30fe830e5a580dd954b025a6ba9cb3bd014dffa0f4634cd73de3e9dd0,
diagnostic 3124035f0005ad1b9fdfd602144921e97a91b0fbf07ad38de58a7431efe393ed.
138 ordinary axiom inventories, exit0; receipt 7533651844.
Recover sparse mask, selected evaluation, prepared-target proofs
from 7533369053, 7533456327, 7533525055 by exact source hashes.
The new preparedTableRefine candidate shares the actual and ideal
dyadic tables, computes the old beta, one-step binade, low and
threshold via memoized finite-prefix functions, and calls the
array-backed selected recurrence. memoPrefix_eq separately checked
on Std Lean4.36. Outside-prefix lookups retain original semantics,
but the selected finite traversal does not require these values.
The selected pass itself remains exact rational arithmetic.
Proposed preparedTableRefine_eq states exact result equality to
adaptiveRefine true under rank, nonnegative input radii/old budgets
and matching dyadic format parameters. Preserve original range guard
and frozen coefficients. Three controls compare alias, overflow,
and ordinary dyadic cases. Automatic mixed arithmetic dispatch and
end-to-end timing still open. No new imports, dependencies or verifier
changes. Registered full-source acceptance required.
Candidate probe SHA256 73394c8678da29833af5b59a9a96d5696f6c8602bd28aa6f6170b47d038b281c.
