# Calibration versus acquisition under a fixed measurement budget (#270)

Date 2026-12-13. Continuation of COVARIANCE_ROBUSTNESS.md (58e6eeac2707bcdaec12bc673150c148a491f19c). Synthetic model, not measured ETH/Segev parameters; no further TS0036 fitting. Prior art: cost-constrained Neyman allocation, Statistics Canada https://www150.statcan.gc.ca/n1/pub/12-001-x/2020002/article/00001/04-eng.htm and exact integer allocation, US Census https://www.census.gov/library/working-papers/2016/adrm/rrs2016-03.html (abstracts/search excerpts). NIST check standards and calibration control https://itl.nist.gov/div898/handbook/mpc/section3/mpc3672.htm and https://www.nist.gov/calibrations/recommended-calibration-interval motivate empirical calibration stability rather than universal frequency. No novelty claim for allocation or linear shrinkage. Repo Search 485a6b9ced5c40dfbbc5e19682e27bd7 FOUND finite CS usages in 56 available corpora; prior accepted shot-level theorem MeasurementDesign.design_dual_bound (run49118387102). New results analytic and exact rational, not new Lean proofs.

## 1. Arbitrary unknown shared bias

Science mean Y=s+b+e, calibration mean Z=b+d+f, same unknown physical bias b during the relevant acquisition window. n science observations, m calibration observations, E[e]=E[f]=0, variances A/n and B/m, uncorrelated noises. Each science costs 1, each calibration costs c>0; n+c*m<=T. Transfer mismatch d bounded |d|<=D, fixed unknown; d=0 ideal. The estimate Y-lambda Z has error (1-lambda)b-lambda d+e-lambda f. In this fixed linear class, finite uniform MSE for arbitrary real b requires lambda=1 and m>0. If d=0, conditional unbiasedness. Worst MSE A/n+B/m+D²; D² is systematic floor, not independent shot noise. Cauchy-Schwarz yields (A/n+B/m)(n+c*m)>=(sqrt(A)+sqrt(c*B))². Equality when n/(c*m)=sqrt(A)/sqrt(c*B), for positive A,B and budget. Thus exact continuous optimum MSE (sqrt(A)+sqrt(c*B))²/T+D². Integer allocations must be checked, not naively rounded. For A=9,B=2,c=2,T=120: n=72,m=24, time shares60% science/40% calibration, variance5/24. Equal time60/30 variance13/60. If D²=1/4 worst MSE11/24; additional shots alone cannot reduce below1/4. Without a trusted calibration/reference, (s,b) and (s+t,b-t) produce same Y, so s is unidentifiable; with unconstrained transfer mismatch d, even Z cannot distinguish (s+t,b-t,d+t). Bounded d yields irreducible ambiguity radius D when the observed noiseless difference is fixed, and the MSE floor D² for this class. Need independent evidence that reference samples the relevant bias, not merely a low-noise reference.

## 2. Random shared bias: shrink correction and decide whether to calibrate

Different model: b zero-mean random, variance q>=0, independent/uncorrelated with e,f; fixed d, |d|<=D. Science signal s fixed. MSE maximized over d is
R(n,m,lambda)=A/n+q(1-lambda)²+lambda²(B/m+D²).
For m>0 put Rcal=B/m+D². Completing the square gives lambda*=q/(q+Rcal) and optimum A/n+q*Rcal/(q+Rcal). For m=0 use lambda=0, risk A/n+q. Conditional unbiasedness for arbitrary b is lost when lambda<1. The zero-mean and variance model must be validated on independent repeated runs, not inferred from a single science record. If mean b is unknown/unbounded, the random-effect result does not justify omitting calibration. No Gaussian assumption needed for this fixed linear MSE analysis; not a claim of optimal nonlinear/Bayesian inference.

Using n=T-c*m the optimum over lambda is continuous on 0<=m<T/c:
r(m)=A/(T-c*m)+q-q²*m/[B+(q+D²)*m].
Derivative c*A/(T-c*m)²-q²*B/[B+(q+D²)*m]², strictly increasing (A,B,c>0, q,D²>=0). Continuous optimum m=0 iff q<=sqrt(c*A*B)/T. Otherwise unique interior optimum
m*=(q*sqrt(B)*T-sqrt(c*A)*B)/(sqrt(c*A)*(q+D²)+c*q*sqrt(B)).
For integers, strict convexity means floor/ceil of feasible real optimum suffice (clamp to feasible range); exact exhaustive comparison below. No-calibration threshold is for continuous relaxation; integer first useful shot may need slightly larger q. For q=0 optimum m=0. As T->infinity at fixed q>0 and D>0, risk floor q*D²/(q+D²) in this model; achieve asymptotically by growing n,m. This differs from D² for arbitrary unknown b. Risk is MSE, not a deterministic error or confidence bound.

## 3. Exact example (arbitrary illustrative units)

A=9, B=2, c=2, T=120. q is variance of a shared bias (NOT SD); D² is squared bound on transfer mismatch. At D=0 continuous threshold q<=1/20. Exhaustively evaluate all 60 feasible integer allocations (m=0..59, n=120-2m). n is a normalized science observation, not an actual laser shot or the previously optimized ON/OFF schedule. A=9 is illustrative, chosen for a rational optimum, not estimated from physical data.

| q | optimal n,m | worst MSE | gain lambda | no calibration MSE |
|---|---|---|---|---|
| 1/100 | 120,0 | 17/200 | 0 | 17/200 |
| 1/20 | 120,0 | 1/8 | 0 | 1/8 |
| 1/10 | 96,12 | 5/32 | 3/8 | 7/40 |
| 1/4 | 82,19 | 407/2214 | 19/27 | 13/40 |
| 1 | 74,23 | 373/1850 | 23/25 | 43/40 |
| 4 | 72,24 | 81/392 | 48/49 | 163/40 |

At q=1, varying D²=0,1/100,1/4,1,4 gives optimal (n,m)=(74,23),(74,23),(80,20),(92,14),(106,7), MSE approximately .20162,.21001,.37176,.63116,.89572. When the calibration does not reliably transfer to science, optimizing repeatability of that calibration has diminishing value. This is not a recommendation to stop physical calibration in the arbitrary-b model.

## 4. Robust design for uncertain q and transfer mismatch

If q in [1/10,1] and D²<=1/4, keep the same estimator and allocation for all q,d. Risk for any fixed lambda is nondecreasing in q and D² because their coefficients are nonnegative. Thus optimal fixed minimax plan over this rectangular set is exactly the optimum at upper endpoints: n=80,m=20,lambda=20/27, worst MSE803/2160=.3717593. It remains unbiased in expectation when d=0 and b zero-mean. At q=1/10,D²=0 its MSE10153/58320 vs oracle5/32, ratio1.11418; at q=1/10,D²=1/4 ratio1.84744 (not a small relative-regret guarantee). Fixed worst-case MSE and relative regret are different objectives. At q=1,D²=0 MSE13681/58320, at q=1,D²=1/4 MSE803/2160. Cannot use bounds as if they were measured; uncertain prior mean or covariance between b and e,f invalidates this guarantee.

## Exact replay

```python
from fractions import Fraction as F
T,A,B,c=120,9,2,2
def risk(n,m,q,D2=F(0)):
    if not m:
        return F(A,n)+q,F(0)
    R=F(B,m)+D2
    k=q/(q+R)
    return F(A,n)+q*R/(q+R),k
def optimum(q,D2=F(0)):
    return min((risk(T-c*m,m,q,D2)[0],m,
                risk(T-c*m,m,q,D2)[1]) for m in range(60))
expected=[(17,200,0),(1,8,0),(5,32,12),(407,2214,19),
          (373,1850,23),(81,392,24)]
for q,(a,b,m0) in zip(map(F,['1/100','1/20','1/10','1/4','1','4']),expected):
    v,m,k=optimum(q)
    assert (v,m)==(F(a,b),m0)
    print(q,T-c*m,m,v,k)
for d,m0 in zip(map(F,['0','1/100','1/4','1','4']),[23,23,20,14,7]):
    v,m,k=optimum(F(1),d)
    assert m==m0
    print("mismatch",d,T-c*m,m,v,k)
assert min((F(A,T-c*m)+F(B,m),m) for m in range(1,60))==(F(5,24),24)
v,m,k=optimum(F(1),F(1,4))
assert (v,m,k)==(F(803,2160),20,F(20,27))
for q in (F(1,10),F(1)):
    for d in (F(0),F(1,4)):
        R=F(A,T-c*m)+(1-k)**2*q+k*k*(F(B,m)+d)
        assert R<=v
        print("robust endpoint",q,d,R)
print("PASS")
```

## Next application

Measure independent repeated calibration/science windows with timestamps; distinguish between within-window shared bias, cross-window drift and transfer mismatch. For ETH, check whether independent dark/reference acquisition tracks ON-only shift without erasing optical signal; for Segev, whether repeated baseline/reference scans track the background at the signal delay. No evidence that either setup fits the present model. Next design question: calibration timing, not only count, with temporal drift model and independently calibrated controls (e.g. bracketing versus one-sided reference); derive how its uncertainty depends on elapsed time and repeatability. Do not select real schedule before calibration data. Upstream PropertyKindCalculus#139 still open/no comments at current check; not a blocker. No new external correspondence or infrastructure.
