# Research checkpoint — 2026-12-13

## Goal agreed with Semen Poklad

Compositional formal verification of measurement processes and optimal experimental design. Research contribution need not be a new physical law or a new mathematical theorem: it may be a rigorously specified, executable, reproducible integration of established metrology, inverse-problem theory, experimental design and formal numerical contracts. Establish prior art before claiming novelty. Human experimental expertise remains indispensable; AI-assisted cross-disciplinary synthesis, source retrieval, proof construction and engineering are complementary, not substitutes.

## Verified baseline

- Issue #270 (independent optical time-reflection identifiability), research branch checkpoint 585ff3aa6bf7f8ad23096615a1b2352c44752a4d. Earlier #266 causal spectral operators and #241 floating-point error contracts provide mathematical context.
- ETH TS0012/TS0036 public data: linear/affine and quadratic predictors, variance floor, witness perturbations, negative centered nonlinear pilot. See ETH_WITNESS_BUDGET.md and ETH_CENTERED_RESIDUAL.md. Exact common additive-offset invariance, no proof of actual detector error or physical signal accuracy. Stop tuning TS0036 without independent evidence.
- NUISANCE_IDENTIFIABILITY.md: quotient by nuisance subspace, indistinguishable states, exact scalar minimax interval, task-specific calibration ker B subset ker T, noise gain and misalignment bias. Analytic and synthetic evidence only; not yet Lean verified.
- Existing Lean exact-real calibration/reference/log/slope contract: main 16db64e1b16136953f6d312967fc53a5d036d7d5, calculator run 49101091378, issue comment 7670971291. 21 declarations checked, including 12 new measurement/slope declarations; no sorryAx. No floating-point or physical validity certificate.
- Segev group: DOI 10.1126/science.aek6411, supplement baseline/covariance and identifiability studies; repeated raw delay scans requested. ETH DOI 10.1364/OE.581998 and dataset DOI 10.3929/ethz-c-000784960; calibration information requested. Original ETH first-author mailbox expired; forwarded to Gallmann and Jünnemann with user authorization. No new response from named addresses in last check; delivery and data availability not established. Do not send further correspondence without explicit instruction.

## Working model

Physical state and nuisance parameters -> instrument forward model and calibration evidence -> identifiable task observables -> experimental design under cost and uncertainty constraints -> reconstruction -> compositional bounds -> checked evidence package. Keep measured assumptions, statistical confidence, deterministic bounds, model discrepancy and arithmetic error separate. A theorem proves an implication from assumptions, not the truth of physical assumptions.

## Next bounded workstream

Start with established measurement model guidance (JCGM GUM-6), c-optimal design/Elfving and estimable contrasts, nuisance and correlated errors, and proof-assistant libraries for linear algebra and optimization. Identify reusable definitions and theorem hypotheses. Review literature before claims of originality; distinguish first-pass mapping from systematic review. Then derive a small task-specific design certificate with a constructive finite example, explicitly recording model and noise assumptions, compare to prior modulation-design work, and formalize the relevant reusable contract using existing Lean runner. No new infrastructure or expensive computation. Preserve negative results, provenance, source revisions, exact QA and readback. Two target applications remain ETH ATAS and Segev optical time reflection; transfer must be conditional on calibrated experimental evidence.

Research contributors: Semen Poklad (human independent researcher) and ChatGPT (OpenAI, GPT-6.2), AI research and computational contributor. No new external publication or production promotion authorized by this checkpoint.
