# Task-specific design with correlated measurements (#270)

Date 2026-12-13. Continuation of MEASUREMENT_PRIOR_ART.md (5ffe6a703d0ed5aaa9ec051a5f17c4ec458fe9d7). No PropertyKindCalculus dependency, no changes to ETH datasets, no physical instrument parameters inferred. Classical linear design and GLS, not a novelty claim. A first finite example with known or bounded covariance, in addition to independent-shot certificate candidate PR #276. Distinct from MODULATION_DESIGN.md's correlated time-ordered sequence model.

## Independent blocks: extension of the dual bound

For block type i, expectation F_i theta, positive definite covariance S_i, positive cost k_i, and independent blocks, let a_i be the estimator coefficient vector for each acquired block (index over actual blocks, repeated types allowed). Unbiasedness for all theta: sum F_i^T a_i = c. Variance V=sum a_i^T S_i a_i. Suppose h obeys (F_i h)^T S_i^-1 (F_i h) <= k_i for all allowed blocks. Then

  (c^T h)^2 = (sum a_i^T F_i h)^2 <= V * sum (F_i h)^T S_i^-1 (F_i h) <= V C

for total cost at most C. Proof: apply Cauchy-Schwarz to concatenated whitened vectors S_i^(1/2) a_i and S_i^(-1/2) F_i h. This is a deterministic algebraic bound on variance in the stated linear unbiased class, with covariance supplied by empirical evidence. No Gaussian assumption. No claim for singular S_i, arbitrary unknown covariance, correlations between blocks, biased estimators, nonlinear response or model discrepancy. For a finite catalogue and fixed allocations, information I=sum F_i^T S_i^-1 F_i. When I is positive definite, min variance is c^T I^-1 c: a_i=S_i^-1 F_i I^-1 c satisfies unbiasedness, and any alternative estimator differs by coefficient increments e_i with sum F_i^T e_i=0. Cross term vanishes, extra variance sum e_i^T S_i e_i >=0. Whitened block extension and GLS argument are analytic here, not new Lean declarations.

## Controlled finite example

Target contrast mu_ON-mu_OFF, both unknown. Three candidate independent block types:
- single ON, variance 4, cost 1;
- single OFF, variance 1, cost 1;
- paired ON/OFF, covariance [[4,2rho],[2rho,1]], cost 2, |rho|<1.

Within-pair correlation is rho. Correlation between different blocks is zero by hypothesis, NOT established by alternating pump pulses. With p pairs, a singleton ON and b singleton OFF, 2p+a+b=12. Information in coordinates (mu_ON,mu_OFF):
  A=a/4+p/(4(1-rho²)), D=b+p/(1-rho²), B=-p rho/(2(1-rho²)),
  I=[[A,B],[B,D]].
If det=AD-B²>0 then V=(A+D+2B)/det. Positive per-shot noise and full rank make additional blocks non-worsening (zero estimator weight allowed), hence considering exact budget suffices for at-most budget optimum. All 47 estimable full-budget allocations (out of 49, two have only one state) checked at each rho using exact rational arithmetic.

| rho | optimal (pairs, single ON, single OFF) | minimum variance | all six pairs variance |
|---|---|---:|---:|
| -4/5 | (0,8,4) | 3/4 | 41/30 |
| 0 | (0,8,4) | 3/4 | 5/6 |
| 1/5 | (4,4,0) | 129/200 | 7/10 |
| 1/2 | (4,4,0) | 15/32 | 1/2 |
| 4/5 | (4,4,0) | 27/100 | 3/10 |
| 19/20 | (3,6,0) | 31/200 | 1/5 |

Reported one minimizing allocation (ties possible, e.g. rho=0). At rho=.8 optimum variance .27 vs .75 unpaired: 64% reduction in this synthetic model, and 10% below six equal pairs. Pairing is beneficial for positive common-mode noise but harmful in some negative correlation regimes. Do not equate rho with pulse time lag or the covariance of any measured optical system.

## One fixed minimax plan under bounded correlation

Suppose rho in [1/5,4/5], all other assumptions fixed. The pointwise optimal plan at lower endpoint is p=4,a=4,b=0. FIX weights per paired ON u=11/80, paired OFF v=-1/4, single ON x=9/80. The weights sum to 1 for ON and -1 for OFF, independent of rho. Its variance is affine in rho with slope 4p u v<0, so worst case is lower endpoint 129/200=.645; at upper endpoint 63/200=.315. Every admissible fixed plan and unbiased linear estimator has worst-case variance >= its variance at lower endpoint >=129/200 by the finite optimality calculation. Thus the fixed plan with these weights attains the exact minimax value. This argument does not assume the estimator knows the actual rho. Contrast with oracle optimum .27 at rho=.8. Robustness conditional on the interval and fixed marginal variances; unknown interval coverage, uncertainty in gains, drifting means, cross-block covariance or correlation-estimation error require separate evidence.

## Executed exact rational replay

```python
from fractions import Fraction as F
def design(rho,p,a,b):
    A=F(a,4)+p/(4*(1-rho*rho)); D=F(b)+p/(1-rho*rho)
    B=-p*rho/(2*(1-rho*rho))
    det=A*D-B*B
    if not det: return None
    z1=(D+B)/det; z2=(-B-A)/det
    u=(z1-2*rho*z2)/(4*(1-rho*rho))
    v=(-2*rho*z1+4*z2)/(4*(1-rho*rho))
    x=z1/4; y=z2
    assert p*u+a*x==1 and p*v+b*y==-1
    V=lambda r: p*(4*u*u+v*v+4*r*u*v)+4*a*x*x+b*y*y
    assert V(rho)==(A+D+2*B)/det
    return V(rho),(u,v,x,y),V
for r in (F(-4,5),F(0),F(1,5),F(1,2),F(4,5),F(19,20)):
    result=[]
    for p in range(7):
        for a in range(13-2*p):
            b=12-2*p-a
            d=design(r,p,a,b)
            if d is not None: result.append((d[0],p,a,b,d[1]))
    assert len(result)==47
    best=min(result)
    print(r,best)
    if r==F(1,5):
        _,p,a,b,_=best
        v,weights,fun=design(r,p,a,b)
        assert weights[0]*weights[1]<0
        assert v==F(129,200) and fun(F(4,5))==F(63,200)
```

Observed exact finite enumeration, including unbiasedness and variance identity for each feasible allocation. The initial execution printed counts in a separate equivalent enumeration and printed robust endpoint values; explicit assertions above reproduce those results. No code module or production changes in this research document.

## Application boundary

ETH and Segev require actual repeated ON/OFF or modulated measurements, reference and time order metadata, joint covariance (not just one standard deviation per channel), switching/cost constraints and a physically justified target contrast. Use independent repeated blocks or an explicit full-covariance model. A full measurement schedule with temporal covariance cannot be reduced to independent pair types by assumption. In absence of data, this is an instructive design certificate and a plan for what to measure, not a claim of achievable optical sensitivity. Upstream NASA/JPL #139 is not a dependency for this algebra. Next: formalize block inequality or certificate by using the existing shot-level theorem with explicit whitening identities, and attach separate bounds on covariance uncertainty/model adequacy.
