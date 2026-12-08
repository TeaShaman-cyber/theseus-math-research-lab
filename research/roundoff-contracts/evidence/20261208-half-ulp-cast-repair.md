# Half-ULP rational cast repair — #241

Registered run 48148120077 at 8a3d733f08631d694ccba0e3ced25ffa4e488ee1
failed, exact probe ca14b8cab34de9b40ac6ae9daaa097d49173f8931b1570bf693babe4e146b43c.
Artifact 16209921807 independently checked, diagnostic SHA256
1554cd129d873dc49653af45ffbc79bd4edf43f8231e2dc861ae32f8118e31ff, exit1.
halfUlp_binade itself printed ordinary axioms. The sole remaining error
is mod_cast for the strict inequality in word_halfUlp; the downstream
theorems remain unaccepted. Explicit cast of the rational inequality
followed by cast_abs and cast_zpow normalization is the candidate repair.
No theorem statement, algorithm, dependency or prior accepted proof change.
Registered re-execution required.
