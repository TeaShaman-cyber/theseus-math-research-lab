# Measurement verification and task-specific design: initial prior-art map (#270)

Date 2026-12-13. Goal checkpoint 8eaaaff3a3ef60ea475acbcb12b224bccb81d0e0. This is a targeted first pass, not an exhaustive systematic review or evidence of novelty. No new TS0036 fitting.

## Sources and reuse boundary

- JCGM GUM-6:2020, https://doi.org/10.59161/JCGMGUM-6-2020 (official PDF, scope and introduction inspected, sections 11.10 and 12 and annex C inspected in text). The guidance includes model adequacy, numerical accuracy, validation and design-specific covariance. Use its distinction between measurand, measurement principle, model effects, uncertainty and independent empirical validation. Formal implications do not establish physical adequacy. This is alignment with guidance, not a compliance certificate.
- Holland-Letz, Dette and Pepelyshev (2011), "A geometric characterization of optimal designs for regression models with correlated observations", https://pubmed.ncbi.nlm.nih.gov/21643483/ and https://pmc.ncbi.nlm.nih.gov/articles/PMC3106301/ . Abstract and search-indexed theorem descriptions inspected; full PMC fetch blocked by CAPTCHA. Established extension of c-optimal design and Elfving geometry to correlated observations. Do not claim arbitrary cross-block correlated acquisitions covered by an independent-block information sum.
- Sagnol (2011), https://doi.org/10.1016/j.jspi.2010.11.031 , preprint https://arxiv.org/abs/0912.5467 . Abstract inspected: finite multiresponse designs, SOCP and linear constraints, model-robust extensions. No claim our certificate is a new design theorem; it is a simple elementary dual bound in this tradition. Full paper still to read.
- CvxLean https://github.com/verified-optimization/CvxLean : README inspected; proof-producing reduction to conic optimization, approximate MOSEK output not itself a checked exact optimum in README example. Candidate reuse of modeling and transformation, not install now.
- Lean LP https://github.com/leanprover/lp : README inspected, describes exact rational certificate checking for solver outputs and separate lp-verify package. External FFI still has runtime trust boundary. Candidate for linear rational subproblems; does not by itself solve arbitrary SOCP, nonlinear design or FP certification. No build or version compatibility established.
- NASA/JPL PropertyKindCalculus, pinned source https://github.com/nasa-jpl/PropertyKindCalculus/tree/50f46a3fbb1706da1619e876959a3c93fb8b5cf9 . GitHub native API verified exact head, README, UNCERTAINTY.md, lakefile.lean, lean-toolchain and source files Allocation.lean and Adequacy/DagBound.lean. Public repository and README Apache-2.0 claim; no license/legal audit. Lean v4.36.0 matches prior MathLab calculator version. The project already formalizes property kinds, physical quantity calculus, model carriers, uncertainty propagation, and FP32 adequacy. DagBound source shows recursive exact/rounded evaluations and arithmetic budget for add/sub/mul/div with denominator regularity. Docs report proof/CI coverage; we have not independently built or audited axioms at this revision. Allocation.lean is a Float-based proportional largest-remainder heuristic for allocating SSPRC numerical propagation samples by |c_i| u_i, not an optimizer of actual optical shots under an identifiability constraint. Do not conflate. UNCERTAINTY.md status prose is not fully consistent (older lines call Stage 4 pending, table describes completed parts); rely on actual source scope and eventually independent replay. README and lakefile explicitly require nonpublic Open-MBEE/prov.lean even for root resolution; no attempt to circumvent. Candidate reuse after authorized dependency availability, or source-level comparison only. Relevant to prior #241 and #270, so avoid cloning/reimplementing generic metrology prematurely.

## A small task-specific design certificate (analytic, no new Lean run)

Let independent zero-mean observations of type i have expected value f_i^T theta, positive per-shot standard deviation sigma_i, cost k_i>0 and n_i shots. The target is c^T theta. For a linear estimator using type means with total weights w_i, require sum_i w_i f_i=c, with w_i=0 on unmeasured types. Variance V=sum_{i:n_i>0} sigma_i^2 w_i^2/n_i. Unequal weights within a type cannot improve this variance when the shots are independent and have the same variance (Cauchy-Schwarz). If sum_i k_i n_i <= C and there is a vector h satisfying |f_i^T h| <= sigma_i sqrt(k_i) for every candidate type, then

  |c^T h| <= sum_i |w_i| sigma_i sqrt(k_i)
            <= sqrt(V) sqrt(sum_i k_i n_i)
            <= sqrt(V C).

Thus V >= (c^T h)^2/C for C>0. A feasible integer allocation and unbiased weights attaining the bound certify global optimality over this stated class; no need to trust the optimizer. If not tight, this is only a lower bound. Requires independent shots, known exact sensitivities/variances/costs, fixed linear model, linear unbiased estimators; no Gaussian assumption, no assertion about biased estimators, nonlinear physical models, drift/correlation or arbitrary unmodeled errors. Correlated observations require full covariance and a different admissible information model. This is a variance bound, not a deterministic error interval. If model discrepancy/rounding have deterministic bounds, combine separately with a valid probabilistic tail bound, not by calling standard deviation a maximum error. Repo Search initial sum_mul_sq_le_sq_mul_sq in mathlib-algebra returned INVALID_ARGUMENT without detail; no cause inferred. Subsequent scoped mathlib-analysis query FOUND norm_inner_le_norm, request 402d01dc0f8a49808031f91698c65291, Mathlib/Analysis/InnerProductSpace/Basic.lean 453–458, commit d13f23b723b8a846827a245b89c10fc7d3f11612. Prior source proof inspected. Not a new Lean certificate.

### Finite worked example

Let theta=(signal, baseline), c=(1,0), f_ON=(1,1), f_OFF=(0,1), optional f_noisyON=(1,1). Per-shot sigma=(2,1,3), unit costs, C=12. h=(3,-1) satisfies dual bounds 2<=2,1<=1,2<=3. Therefore V>=9/12=3/4. n=(8,4,0), w=(1,-1,0) attains 4/8+1/4=3/4. Balanced 6/6 gives 5/6, optimal variance is 10% lower than balanced. Standard deviation ratio sqrt(.9), ~5.13% reduction. Synthetic units, not ETH or Segev measured variances, no actual optimal schedule inferred.

Executed exact Fraction enumeration in repo VM:

```python
from fractions import Fraction as F
rows = [(F(4,n)+F(1,12-n),n,12-n) for n in range(1,12)]
assert min(rows)==(F(3,4),8,4)
rows3=[]
for n1 in range(13):
    for n2 in range(1,13-n1):
        n3=12-n1-n2
        I=F(n1,4)+F(n3,9)
        if I:
            v=1/I+F(1,n2)
            assert v>=F(3,4)
            rows3.append((v,n1,n2,n3))
assert len(rows3)==77
assert min(rows3)==(F(3,4),8,4,0)
```

Observed PASS, all 11 two-type and 77 estimable three-type full-budget allocations. The inverse-variance weighted ON mean is the minimum variance unbiased combination of the two ON types, by the same Cauchy-Schwarz argument. Finite enumeration supports the example, not general proof. Earlier MODULATION_DESIGN.md already demonstrates that time ordering under AR(1) and drift cancellation can matter even at identical counts. Retain the temporal model rather than blindly apply independent-design formula.

## Next bounded step

Formalize the finite dual inequality and exact witness in existing Lean calculator, with explicit real-vector/finite-sum hypotheses and audit of axioms. Separate proof of numerical optimum from actual experiment admissibility (switching cost, dark-reference calibration, signal drift, correlation, covariance uncertainty). Review Sagnol and correlated-design full texts and PKC source for possible reuse; no broad dependency import or costly build until needed. For ETH: target reference spectrum or specified spectral functional with independent witness calibration. For Segev: integrated reflection or calibrated amplitude contrast, with repeated scans, baseline and covariance evidence. Neither group has supplied required calibration in this workstream. No new external messages, no physical accuracy or originality claim.
