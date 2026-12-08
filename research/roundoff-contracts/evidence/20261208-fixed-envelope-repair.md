# Fixed-envelope candidate correction — #241

First registered execution 48142720728 at fe5c19894c32f49351ed892ef7c89bb73dbdfebf
failed with exact cache hit, preflight PASS, Lean rejected, exit 1.
Artifact 16207135855 independently inspected. Source SHA256
5f9100fc7368108d6165ccb518510f55f09708ba2222ee69a370cebabb8bac66;
diagnostic SHA256 d05aedb723d84272786dc620562fb77b5140b8ae66bfd33b982185f12102e717.
The local endpoint, monotonicity and exactHint_sound proofs printed only
ordinary axioms. The global exactRefine_sound failed at two goals:
definitional alias x vs idealEval after rewrite, and broad simp_all recursion
in off-prefix nonnegativity. The candidate now uses a typed ideal equation
and explicitly assigns zero local budget outside the finite prefix, matching
computedBeta's off-prefix semantics. This avoids the unnecessary exactHint
nonnegativity proof on unused nodes. No change to theorem statement,
valid in-prefix local budgets, range checks, prior accepted source or imports.
Actual registered re-execution is required; no acceptance claimed yet.
