# Research QA

Research mechanics are infrastructure. CI checks reproducibility, exact inputs, and declared invariants; it does not judge theorem truth.

## Finite discovery campaigns

The first non-RH pass is governed by the versioned
[`campaigns/first-non-rh-pass-v0.json`](campaigns/first-non-rh-pass-v0.json).
The native `./tools/dev/check` protects its exit criteria and independent seam
ownership via `tests/test_campaign_lifecycle.py`. This is a **structural QA
contract**, not a task scheduler or an automatic GitHub issue-closing robot.

The first pass freezes the accepted FLT regular release identity and the existing
`flt-bridge-v0` research smoke: one receipt at most, not a moving corpus set.
Later corpus additions require a new bounded pass, not enlargement of #18.

Scientific completion is established by an actual bounded research receipt and
handoff/disposition in the owning issue. Negative results and declared corpus
boundaries are valid; solving all discovered mathematics or closing offspring
issues is not a prerequisite to finishing a finite discovery campaign.

## Lanes

1. `./tools/dev/check` — blocking deterministic scientific baseline.
2. `research-probe.yml` — manual registered baseline probe with receipt artifact.
3. `mcp-witness.yml` — MCP-backed independent witness lane: GitHub runner -> pinned mcporter -> confirmed external MCP provider.

Wolfram is the first confirmed CI provider. The runner does not install Wolfram Engine; mcporter calls the official Wolfram Cloud MCP.

### Independent witness is advisory, not a proof-acceptance gate

The network lane is deliberately separate from mandatory deterministic `Research QA`.
This follows the already implemented `nakama-test` network-advisory contract
([PR #19](https://github.com/TeaShaman-cyber/nakama-test/pull/19),
[PR #20](https://github.com/TeaShaman-cyber/nakama-test/pull/20)) and the
original math-lab design in [Issue #21](https://github.com/TeaShaman-cyber/theseus-math-research-lab/issues/21).

| Source-bound witness receipt `result` | Advisory exit | Meaning |
| --- | --- | --- |
| `PASS` | 0 | The exact external probe reported `pass:true`; not a mathematical theorem certificate |
| `FAIL_ASSERTION` | 1 | Actual valid `pass:false` from Wolfram: independent invariant failed, do not promote |
| `DEGRADED_EXTERNAL_WITNESS` | 0 | Transport/provider/mcporter unavailable or response malformed: **no Wolfram verification** |

On a provider timeout/503 or missing mcporter installation, the adapter still
writes the exact-rendered probe/input SHA bindings, JSON disposition and original
`.raw.txt` evidence; the workflow uploads them even when the assertion fails.
The PR job may show `SUCCESS` when its receipt says `DEGRADED_EXTERNAL_WITNESS`:
that means **the advisory lane completed its reporting contract only**. It does
not substitute for the deterministic baseline, a real `PASS` witness, the
source-pinned Lean calculator, or independent scientific review.
The GitHub Actions step summary explicitly displays the receipt verdict.
Changes to this acceptance policy are coordinated under [Issue #9](https://github.com/TeaShaman-cyber/theseus-math-research-lab/issues/9).

Precise Special Functions is directly verified as a ChatGPT capability, but its public mcporter endpoint is currently unknown, so it is registered as non-CI-eligible until transport is confirmed. This distinction prevents capability in one runtime from being misreported as capability in another.

## Pre-Codex engineering gate (#226)

Run on Python 3.12:

```sh
python -m pip install --require-hashes --only-binary :all: -r requirements/qa.lock
./tools/dev/bootstrap-linters
./tools/dev/check
```

This reuses the Session Search contour at
`41c0c79c9e001eed588ee7520bdc2b98378f7818` (Ruff profile, shell/workflow
auditor and archive/hash-pinned bootstrap), and the Chat Exporter Radon /
coverage.py adapter at `d14bbd6dff86b630c4d907d01805b661b3569a07`.
Both scientific and QA Python requirements have resolved hash-locked Linux
x86_64/Python 3.12 wheels; the source requirement files are retained for
reviewable lock regeneration.
No Go, JS, SQL or runtime-client checks were imported because they do not
measure this lab's Python/Lean implementation.

- Required: tracked shell syntax, ShellCheck 0.11.0, actionlint 1.7.12,
  Zizmor 1.30.1 (offline, high findings block, lower findings advisory;
  tool/invocation failures block), Ruff 0.16.8 correctness profile,
  repository structure, existing unittest and all three deterministic
  probes. Python lint includes the extensionless Wolfram entrypoint.
  No auto-fixes, formatting churn, or removal of existing proof checks.
- Advisory: CRAP, with Radon 6.0.1 and coverage.py 7.18.0. The canonical
  test/probe execution generates branch coverage and XML/JSON reports
  without a duplicate suite run. CRAP uses per-function regions matched
  by source path, start line and function name, preferring branch
  coverage and explicitly falling back to lines for zero branch points.
  Missing or ambiguous function evidence is UNKNOWN; no score threshold
  is a merge gate. Neither branch nor line coverage is basis-path coverage.
- Scope: tracked executable Python outside tests, including research
  scripts and the extensionless Wolfram entrypoint. Excluded tests still
  undergo required lint and execution where registered. Research-specific
  experiments and Lean runner paths not exercised by this suite may be
  unmeasured; no claim of whole-repository coverage or Lean CRAP.
- Set `THESEUS_MATH_QA_OUT` to a new directory outside the checkout to
  retain reports; hosted QA uploads them. The CRAP report identifies HEAD,
  HEAD tree, tracked-clean status, individual source SHA-256s and tool
  versions. Dirty local reports are diagnostic, not exact-commit
  acceptance. Hosted merge-tree reports must not be used as PR-head
  Sonar coverage unless trees match.
- Current SonarCloud analysis already exists; Quality Gate OK is distinct
  from open code-scanning alerts and from coverage import. #226 baseline
  found coverage metrics absent and 11 open main-branch alerts. XML is
  generated but not yet imported into Sonar; qualify the project-scoped
  OIDC/manual-scanner migration and coverage scope separately, avoiding a
  duplicate automatic scanner or changes to organization settings.
- Next: target the measured CRAP hotspots and verify previously unmeasured
  paths with risk-proportional contract/property/mutation tests. Preserve
  negative results. No global numeric threshold or blanket review of
  mathematical proofs.

The gate runs before requesting engineering model review. Existing automatic
provider review on PR opening is a separate setting; this gate does not
claim to enforce ordering of those automatic requests. Proof-only
acceptance remains governed by AGENTS.md and #196, with exact Lean/axiom
evidence rather than model approval.

### Coverage import preflight (no scanner cutover)

Hosted Research QA now validates the existing CRAP inventory, source SHA-256s,
clean measured tree and Cobertura XML against coverage.py JSON (line hits and
per-line branch counts) before publishing `sonar-scope.json`. This is a
preflight receipt, not a Sonar analysis. It distinguishes measured Python
paths, unmeasured Python paths and the extensionless Wolfram entrypoint;
never treat absent evidence as 100% coverage. The original reports remain
unchanged. To validate an artifact against a candidate scan checkout with
its measured commit available in Git:

```sh
jq -n --arg expected_sha "$MEASURED_SHA" \
  --rawfile report_json "$EVIDENCE/python-crap.json" \
  --rawfile coverage_json "$EVIDENCE/python-coverage.json" \
  --rawfile xml "$EVIDENCE/python-coverage.xml" \
  '{expected_sha:$expected_sha,report_json:$report_json,coverage_json:$coverage_json,xml:$xml}' \
  | python tools/research/sonar_scope.py
```

The expected SHA must come from the trusted CI event/artifact provenance, not
from the report being checked. The verifier rejects different trees, dirty
checkouts, mismatched source inventories and coverage point discrepancies;
it does not authenticate a forged runner report or certify test adequacy.
The existing automatic Sonar analysis is not changed. Before CI-scanner
activation, verify project-scoped authentication, analysis mode and the
actual scanner path/coverage scope (including the extensionless entrypoint);
retain static checks for unmeasured sources. Do not run competing scanners.

### CI-based Sonar coverage (#226)

The scanner job reuses the already measured QA artifact, independently
revalidates its Git tree and coverage points against the exact PR head
(or main commit), then uses the pinned SonarSource OIDC authentication
and scanner actions adopted by Session Search #380/#381. No stored token.
External fork PRs do not get the OIDC scanner job.
Unmeasured Python sources remain in static analysis; only coverage
exclusions are derived from the verified inventory. The extensionless
Wolfram entrypoint is measured locally and the initial main scanner
actually reported coverage for it despite the default Python suffix setting.
Explicit test scope (`tests/**,**/test_*.py`) mirrors the coverage inventory:
test files remain analyzed as tests, not counted as production coverage.
The first main analysis incorrectly classified tests as sources (37.6%
coverage across 2373 lines); #228 corrects classification, not the gate
threshold. The six unmeasured research Python sources retain static analysis.

Operator cutover: with the CI workflow available, set only this project's
sonar.autoscan.enabled=false via authenticated Sonar CLI, then set the
repository variable SONAR_CI_ENABLED=true. Verify actual CI scan,
project gate and coverage metrics. Do not run automatic and CI analyses
concurrently. If scanner authentication or coverage import cannot be
established, disable the repository variable before restoring automatic
analysis. Do not modify organization-wide settings, permissions or gate
thresholds. A successful preflight is not a successful scanner run.
