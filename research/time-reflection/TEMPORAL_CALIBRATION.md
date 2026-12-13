# Temporal calibration: exact drift budgets and finite schedules (#270)

Continuation of CALIBRATION_ALLOCATION.md at 5835dae8f31f597d512cfdc898f76b1590ceb21d. No new dependencies, no TS0036 fit or physical detector parameters inferred. Classical drift-eliminating designs precede this work: NIST handbook https://www.itl.nist.gov/div898/handbook/mpc/section3/mpc3312.htm ; Doiron (1993) https://pmc.ncbi.nlm.nih.gov/articles/PMC4909179/ ; Swanson & Schlamminger https://arxiv.org/abs/1009.1894 (also in MODULATION_DESIGN.md). NIST Allan variance time-series study https://www.nist.gov/publications/allan-variance-time-series-models-measurement-data motivates separating white noise, random walk and other temporal structure. Source descriptions inspected, not exhaustive review. No novelty claim for drift contrasts. Repo Search c5b558b5e36142229220bc99bd0a78b0 and 84fb8d44af114aae8a9c4beb9b7b538f returned lexical matches across 56 available corpora but no directly useful interpolation/summation lemma; finite telescoping below proved analytically. Existing independent-shot certificate remains accepted. No new Lean run.

## Discrete time and sharp error budget

N equally spaced time slots (unit time step), a constant signal s; at science slots observation s+b_t+W_t+e_t, at independent reference slots b_t+W_t+e_t. Reference must track same additive drift without measuring s. b_t deterministic unknown, W_0=0 and increments W_k-W_(k-1) zero mean, uncorrelated with variance q and uncorrelated with all measurement noise e_t. e_t mutually uncorrelated, mean zero, variance A on science and B on reference. Not assuming Gaussian. Target is constant s or fixed common contrast, not reconstructing arbitrary time-varying signal. Equal weights within each class: w_t=1/n science, -1/m reference; sum w=0 and science sum=1. Arbitrary affine deterministic drift cancelled iff sum t*w_t=0 (same time centroid of science/reference). If this fails, unrestricted linear drift gives unbounded worst MSE.

Let z_k=sum_{t=k}^{N-1} w_t, k=1..N-1, and v_j=sum_{k=j}^{N-1} z_k, j=2..N-1. From b_t=b_0+sum_{k=1}^t Delta b_k, sum w_t b_t=sum z_k Delta b_k. And sum z_k=sum t*w_t=0. Expand Delta b_k=Delta b_1+sum_{j=2}^k Delta² b_j, giving sum w_t b_t=sum v_j Delta² b_j. If |Delta² b_j|<=K, exact worst absolute bias K sum |v_j|; attained by choosing each second difference K sign(v_j), unrestricted initial value and first difference. No smoothness assumption between sampled times. Random walk variance q sum z_k² follows directly by independence/uncorrelated increments. Thus exact worst MSE within these model assumptions:

  A/n+B/m + q sum z_k² + K² (sum |v_j|)².

K is a bound on second difference (not variance). For step h, a twice differentiable trend with |b''|<=M implies K<=M h²; random-walk diffusion rate times h gives q. Distinct from laser pump-probe delay. Curvature and random walk are different components of model. All unknown cross-correlations, state-dependent reference transfer, time jitter and changing signal require separate budgets. Covariance from reference reuse is not independent per corrected observation; the contrast calculation includes each acquired observation only once.

## Finite design

N=12, A=4, B=1, equal slot costs (not earlier cost2 example); reference count allowed to vary. Hard cap on number of transitions between reference and science, not a physical switching duration model. Enumerate all 4094 nontrivial binary schedules; 136 cancel affine drift, of which 33 have four references. Exact global optimum within equal-class-weight, affine-cancelling finite class only; weighted contrasts, unequal spacings and hardware overhead not optimized.

For q=1/4,K=1/10:

| Maximum transitions | Representative optimal pattern | n,m | MSE |
|---:|---|---|---:|
| 2 | SSSSRRRRSSSS | 8,4 | 2649/1600 |
| 4 | SSRRSSSSRRSS | 8,4 | 1389/1600 |
| 6 | SRSSRSSSRRSS | 8,4 | 105/128 |
| unrestricted | SRSSRSSRSSRS | 8,4 | 627/800 |

S=science, R=reference. Ties possible. Symmetric endpoint bracketing RRSSSSSSSSRR: white variance3/4, random-walk multiplier17/16, curvature multiplier10; worst MSE129/64. Unrestricted selected has multipliers1/8 and1/2, MSE627/800 (61.12% below this endpoint schedule). For pure random walk q=1/4,K=0: best with <=2 switches65/64, unrestricted25/32. If q=K=0: min3/4 regardless of optimal timing within balanced affine-cancelling schedules. Stronger curvature K=1 with q=1/4 and cap6: optimum changes counts to 6 science and 6 reference, MSE15/8; no universal number allocation. At cap4, optimum 10 science/2 ref, MSE847/200. These are illustrative model choices, not apparatus settings. More frequent switching may cost real time or create memory effects; earlier MODULATION_DESIGN.md explicitly treats lag1 carryover, absent here.

One-sided reference RRRRSSSSSSSS has different centroids (difference6 slots), hence unbounded bias for unknown affine slope; more references in that same group cannot remove ambiguity without drift assumptions. A symmetric bracket removes affine drift exactly but not arbitrary curvature or random walk. The optimum above is conditional on both q,K; objective monotone for every fixed schedule, so using upper endpoints of independently justified rectangular q,K bounds gives minimax fixed schedule in same finite class. No claim that sample estimates establish those bounds.

## Exact replay and independent identity checks

```python
from itertools import combinations
from fractions import Fraction as F
N=12
rows=[]
for m in range(1,N):
    n=N-m
    for refs in combinations(range(N),m):
        w=[-F(1,m) if t in refs else F(1,n) for t in range(N)]
        assert sum(w)==0
        if sum(t*w[t] for t in range(N)):
            continue
        z=[sum(w[k:]) for k in range(1,N)]
        zz=[sum(z[k:]) for k in range(1,N-1)]
        assert sum(z)==0
        b=sum(map(abs,zz));d=sum(v*v for v in z)
        # Direct covariance with min(t,u), no tail-sum representation.
        assert d==sum(w[t]*w[u]*min(t,u) for t in range(N) for u in range(N))
        # Construct worst curvature sequence with arbitrary affine initial conditions.
        trend=[F(3),F(5)]
        for v in zz:
            trend.append(2*trend[-1]-trend[-2]+(1 if v>0 else -1 if v<0 else 0))
        assert sum(a*x for a,x in zip(w,trend))==b
        pat=''.join('R' if t in refs else 'S' for t in range(N))
        sw=sum(x!=y for x,y in zip(pat,pat[1:]))
        rows.append((F(4,n)+F(1,m),d,b,sw,pat,m))
assert len(rows)==136 and sum(r[-1]==4 for r in rows)==33
def best(q,K,cap):
    return min((v+q*d+(K*b)**2,pat,m,sw,v,d,b)
               for v,d,b,sw,pat,m in rows if sw<=cap)
for cap,val in zip((2,4,6,11),(F(2649,1600),F(1389,1600),F(105,128),F(627,800))):
    r=best(F(1,4),F(1,10),cap)
    assert r[0]==val
    print(cap,r)
assert best(F(1,4),F(0),2)[0]==F(65,64)
assert best(F(1,4),F(0),11)[0]==F(25,32)
assert best(F(0),F(0),11)[0]==F(3,4)
assert best(F(1,4),F(1),6)[:3]==(F(15,8),'RSSRRSSRRSSR',6)
v,d,b,sw,pat,m=next(r for r in rows if r[4]=='RRSSSSSSSSRR')
assert v+F(1,4)*d+(b/10)**2==F(129,64)
print("PASS",len(rows), "relative MSE", F(627,800)/F(129,64))
```

## Empirical bridge, next step

No unconditional physical guarantee without independent reference transfer and time-series evidence. Use actual timestamps and independent dark/reference runs at several lags; estimate white noise and increment covariance, validate affine/curvature assumptions and switching effects on held-out blocks. For the simplified zero-mean random walk plus iid reference noise, the second difference at lag h has variance 2 q_h+6 B (q_h is increment variance for h, B is per-reference white variance), assuming disjoint increments; overlapping second differences are correlated. At lags h and 2h, if random-walk increments scale linearly with h, population variances V_h,V_2h imply q_h=(V_2h-V_h)/2 and B=(2 V_h-V_2h)/6. Constant deterministic curvature contributes to mean second difference, variable curvature can contribute variance: cannot identify both processes from only these two moments without assumptions. Negative estimates or disagreement at other lags flag model mismatch/sampling error, not permission to clip and claim validity. Independent replication and uncertainty intervals needed before using any empirical q,K. This is a candidate diagnostic, not yet tested on optical archives. Earlier TS0036 archive block ordering does not establish physical time intervals. Reuse earlier public data only for an explicitly bounded held-out diagnostic if timing and reference conditions are supported; otherwise seek actual calibration data. No new correspondence or production changes.
