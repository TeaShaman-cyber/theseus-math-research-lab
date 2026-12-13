# Covariance uncertainty, allocation stability and fixed weights (#270)

Date 2026-12-13. Continuation of CORRELATED_MEASUREMENT_DESIGN.md, head 24c15420c39fe0c1003b3d213f248bedf4ff961d. No actual detector covariance available; no TS0036 refit or new dependencies. Classical matrix inequalities and finite polynomial certificates; no novelty claim.

## Relative covariance envelope

For every feasible allocation j and every unbiased coefficient vector w, suppose nominal positive definite S0_j and true S_j satisfy L S0_j <= S_j <= U S0_j in Loewner order, 0<L<=U. Same feasible sets and forward model, positive costs, fixed linear unbiased target. Then L V0(w)<=V(w)<=U V0(w). If (j0,w0) minimizes nominal variance globally, its true variance is <=(U/L) times the true optimum over all j,w. Proof: V(w0)<=U V0(w0)<=U V0(w*)<=(U/L)V(w*). Sufficient allocation stability: if U v0_j0 < L v0_j for every competitor, the nominal allocation remains uniquely optimal, allowing reoptimized weights. For symmetric envelope L=1-e,U=1+e, the nominal gap criterion e<(v_next-v_best)/(v_next+v_best). These are variance bounds, not deterministic bounds on realized errors. A common positive scaling of covariance changes variance but not optimum. Unbiasedness excludes model bias; covariance uncertainty cannot establish the true forward model.

For a fixed allocation, a sharper bound follows from the Kantorovich inequality. Let y=S0^(1/2)w and A=S0^(-1/2) S S0^(-1/2), spectrum in [L,U]. Nominal minimum norm y0 is orthogonal to the homogeneous feasible perturbation space, so y0^T y=||y0||² for every feasible y. For nonzero target and attained minima, weighted Cauchy-Schwarz implies true optimum variance >=||y0||^4/(y0^T A^-1 y0). Consequently the fixed nominal GLS weights have true variance ratio at most (y0^T A y0)(y0^T A^-1 y0)/||y0||^4 <= (U+L)^2/(4UL). For the last inequality, take normalized spectral weights of y0, use lambda+LU/lambda<=L+U, then AM-GM. Symmetric envelope gives 1/(1-e²). This bound does NOT cover choosing the wrong allocation; that uses U/L. Repo Search request 7b0971ff971c4e23b84d1a2dfd4d8a39 searched 56 available corpora for Kantorovich inequality, UNKNOWN/no hits; not absence of a theorem. Prior finite Cauchy-Schwarz retrieval c77b9cea100b41ecac70d5c8fbb4e34c and now verified MeasurementDesign.design_dual_bound are related. New inequalities derived analytically, no new Lean run.

## Exact allocation stability over a continuous interval

Same independent-block toy model: singleton ON variance4, OFF variance1, pair covariance [[4,2rho],[2rho,1]], cost2 per pair, budget12, both means unknown. From earlier inverse information expression, for p pairs,a single ON,b single OFF, V_j = Q_j/D_j with
Q_j=(a+4b)(1-rho²)+5p-4p rho,
D_j=ab(1-rho²)+p(a+b)+p².
D_j>0 for all estimable allocations and |rho|<1. For (4,4,0), V_best=(6-4rho-rho²)/8. At rho=1/2 nominal best15/32, runner-up33/70 from (5,2,0), generic symmetric gap criterion e<1/351 (0.285%). For the paired covariance relative to rho0=1/2, L=min(1,(1+rho)/(1+rho0),(1-rho)/(1-rho0)), U=max of same; eigenvalues follow simultaneous diagonalization after marginal-SD normalization. At rho=.2 and .8, generic global bounds U/L are 2 and3 respectively. Generic gap is conservative because actual perturbations are structured.

Instead prove every competitor difference positive throughout [1/5,4/5]. Polynomial P_j=8Q_j-(6-4rho-rho²)D_j has degree<=4. Substitute rho=l+(h-l)t, express in degree-4 Bernstein basis binom(4,k)t^k(1-t)^(4-k) on t in [0,1]. Basis nonnegative and sums to 1. All 46 competitor polynomials have strictly positive Bernstein coefficients on the entire interval, minimum 9/50 (exact rational, unnormalized polynomial numerator). Thus (4,4,0) uniquely optimal allocation throughout, not merely on grid. No claim outside interval; at rho=.95 previous optimum (3,6,0). Fixed nominal weights at rho=.5 are paired ON5/32, paired OFF-1/4, single ON3/32, unbiased for all rho. Their variance V_fixed=(25-20rho)/32, excess over oracle=(rho-1/2)²/8. Since V_best decreases on interval and >=27/100, excess<=9/800, ratio<=25/24, equality at rho=.8. At rho=.2 ratio175/172. The minimax weights from previous work (11/80,-1/4,9/80) minimize worst absolute variance (.645), whereas nominal midpoint weights have worst variance .65625 and guarantee at most 4.167% excess over oracle pointwise. Do not equate minimax absolute variance with minimax relative regret; the midpoint weights are not claimed optimal for relative regret.

## Unmodeled correlations counterexample

For any unbiased contrast of two unknown means, sum of ON weights=1 and OFF=-1. A random common additive term across all shots cancels because total weight0. An independent random offset shared by every ON shot, with variance tau², instead adds exactly tau² to variance of EVERY unbiased linear contrast regardless of count/allocation, since ON sum1. Covariance update tau² u u^T, u indicator of ON. This creates a floor and invalidates the block-independent covariance model unless explicitly included. For nominal .46875 and tau²=1 actual variance1.46875; additional shots alone cannot remove the floor. No actual experimental claim. Need cross-block time order, independent repeated runs and calibration to bound this component. This complements earlier protected observable results.

## Exact reproducible certificate

```python
from fractions import Fraction as F
from math import comb

def difference(p,a,b):
    q=[a+4*b+5*p,-4*p,-a-4*b]
    d=[a*b+p*(a+b)+p*p,0,-a*b]
    r=[F(0)]*5
    for i,x in enumerate(q):
        r[i]+=8*x
    for i,x in enumerate([6,-4,-1]):
        for j,y in enumerate(d):
            r[i+j]-=x*y
    return r

def bernstein(c,l,h):
    n=len(c)-1
    v=[sum(F(c[j])*comb(j,i)*l**(j-i)*(h-l)**i
           for j in range(i,n+1)) for i in range(n+1)]
    return [sum(v[i]*F(comb(k,i),comb(n,i))
                for i in range(k+1)) for k in range(n+1)]

l,h=F(1,5),F(4,5)
coefficients=[]
for p in range(7):
    for a in range(13-2*p):
        b=12-2*p-a
        if (p,a,b)==(4,4,0) or (p==0 and a*b==0):
            continue
        coefficients.append(bernstein(difference(p,a,b),l,h))
assert len(coefficients)==46
assert min(map(min,coefficients))==F(9,50)
def best(r):
    return (6-4*r-r*r)/8
def fixed(r):
    return (25-20*r)/32
assert best(h)==F(27,100) and fixed(h)/best(h)==F(25,24)
assert fixed(l)/best(l)==F(175,172)
assert (F(33,70)-F(15,32))/(F(33,70)+F(15,32))==F(1,351)
print("PASS",len(coefficients),min(map(min,coefficients)),fixed(h)/best(h))
```

This certificate uses exact Fraction arithmetic, not sampled rho values or numerical root finding. General polynomial-to-Bernstein identity and positivity argument supplied analytically; not yet formalized in Lean. Next: derive/validate empirical covariance envelope using independent calibration blocks and measured cross-block correlations; investigate physical shot counts versus calibration cost. Formalize small polynomial/relative-envelope lemmas when needed, not a bespoke optimizer or new infrastructure.

## Formal receipt from previous iteration

Run https://github.com/TeaShaman-cyber/theseus-math-research-lab/actions/runs/49118387102 completed SUCCESS at main 75ef9904dc8fbc8041be9afc17467991e83d011d. Downloaded exact artifact; PASS/ELABORATES, preflight PASS, cache hit, return0; probe SHA256 e7b4aaab6e89c6e2c557a354ccc7545453e866767a6fe1ae9ea609f9dcb3defc. Receipt SHA256 55717ac5559e7ac26369d9880a856b4907d0c6f331cb07ed8e993958dcde3c7a, diagnostics cdcf2be71fb7068b4581bcf2190d27811fe43c1c81971fda7bcb398b145ad193, match receipt. All 26 distinct declarations audited, only propext, Classical.choice, Quot.sound; no sorryAx or error. Five new MeasurementDesign declarations: design_dual_bound, two_type_lower, two_type_attains, balanced_penalty, example_dual_feasible. Lean4.36.0 commit611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, FloatLib cae852a3ad458573386ec4574c0a46960fb5ac30. Prior independent-shot algebra formally accepted, not covariance/physical/statistical model validation. No new external correspondence.
