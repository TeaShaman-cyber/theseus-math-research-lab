# Mathematics Research Lab — review routing

Apply the Theseus Project Contract first. Classify the actual complete base-to-head
diff, not the PR title or author. Mixed or uncertain changes take the engineering
route. A clean review is not mathematical evidence.

## Proof-only route

Use for mathematical declarations and proofs in registered
`lean-calculator/probes/*.lean` and append-only mathematical verification receipts
in `research/*/evidence/`. Inspect the content as well as the paths: executable
tooling, imports with new trust/dependency effects, verifier or policy changes,
and changes to existing evidence do not qualify. Do not classify executable
metaprogramming or changes to the proof checker as pure mathematics.

- Do not request or wait for routine Codex code review. Automatic reviews, if
  still enabled at the provider, are advisory for this route; investigate any
  actual consequential finding. Keep existing deterministic repository checks.
- Preserve the exact mathematical target, hypotheses, domain and prior accepted
  results. Review the theorem statement against the research question; avoid
  vacuous premises, weakened conclusions and unintended scope changes.
- Require the registered Lean run on the exact source/probe/toolchain, successful
  elaboration and independent receipt/diagnostic verification for scientific
  acceptance. Inspect the axiom inventory of each claimed theorem; reject
  sorryAx and unapproved assumptions. Check negative controls or statement
  identity where applicable. CI or a model review cannot substitute for this.
- The existing calculator runs on main only. Merging an isolated candidate after
  repository QA is not proof acceptance. A failed or unavailable Lean run leaves
  the candidate unaccepted; preserve its receipt and repair or record the blocker.
- A final result intended for scientific correspondence/publication needs a
  separate substantive independent review of the formal statement, assumptions,
  mathematical argument and provenance. External release remains explicit.

## Engineering and mixed route

Run the canonical `./tools/dev/check` before requesting model review; see
[QA/README.md](QA/README.md#pre-codex-engineering-gate-226) for pinned tool
bootstrap, scope, coverage, advisory CRAP and workflow-security diagnostics.
Resolve deterministic failures first; never equate advisory findings with PASS.

Changes to tools, tests, workflows, dependency manifests, registry, governance,
verification infrastructure or any non-proof behavior retain the existing
engineering QA and exact-head independent Codex review before routine merge.
Request review explicitly when automatic review has not already run; do not
duplicate a review. Do not treat quota exhaustion as a clean review. Preserve
all existing applicable tests and security requirements.

## Code Review Rules

Focus on changes to executable research tooling, evidence integrity, reproducibility
and verification boundaries. Flag consequential theorem-statement weakening,
unapproved axioms or falsified receipts. Do not duplicate deterministic Lean
diagnostics or ordinary formatting checks. The final mathematical acceptance
authority is the exact audited Lean result and the scientific statement audit,
not the Codex review status.

## Provider setting

Repository instructions govern the agent's review/merge behavior, not the
provider's automatic review trigger. Prefer manual-only Code Review for this
repository, with explicit `@codex review` for engineering/mixed PRs. Verify the
provider setting separately; do not claim automatic reviews are disabled based
on this file. Do not change other repositories' settings.
