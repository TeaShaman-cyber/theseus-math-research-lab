"""Exact finite-block modulation controls, not measured laser noise."""
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path


def signs(pattern):
    if not pattern or any(x not in 'AB' for x in pattern):
        raise ValueError('expected nonempty A/B pattern')
    return tuple(1 if x=='A' else -1 for x in pattern)


def balanced_patterns(n):
    if n<2 or n%2 or n>20:
        raise ValueError('even block length 2..20 required')
    out=[]
    for inds in combinations(range(n),n//2):
        a=['B']*n
        for i in inds:
            a[i]='A'
        out.append(''.join(a))
    return out


def moments(pattern,degree):
    a=signs(pattern)
    return tuple(sum(x*i**d for i,x in enumerate(a)) for d in range(degree+1))


def autocorrelation(pattern,lag):
    a=signs(pattern)
    return sum(x*a[(i-lag)%len(a)] for i,x in enumerate(a))


def parity(pattern):
    return sum(x*(-1)**i for i,x in enumerate(signs(pattern)))


def ar_variance(pattern,rho):
    a=signs(pattern)
    rho=F(rho)
    if abs(rho)>=1 or sum(a):
        raise ValueError('stationary AR1 and balanced pattern required')
    n=len(a)
    return F(4,n*n)*(n+2*sum(rho**lag*sum(a[i]*a[i-lag]
                               for i in range(lag,n)) for lag in range(1,n)))


def residual_memory(pattern,r):
    """Bias multiplier for lag1 gain h, exponential continuation r, periodic state."""
    a=signs(pattern)
    r=F(r)
    if sum(a) or not 0<=r<1:
        raise ValueError('balanced pattern and decaying memory required')
    n=len(a)
    return sum(F(autocorrelation(pattern,lag),n)*r**(lag-1)
               for lag in range(1,n+1))/(1-r**n)


def candidates(n):
    return [s for s in balanced_patterns(n) if moments(s,2)==(0,0,0) and parity(s)==0]


def select_design(n,rho):
    c=[s for s in candidates(n) if autocorrelation(s,1)==0]
    if not c:
        raise ValueError('no feasible pattern')
    return min(c,key=lambda s:(ar_variance(s,rho),s)),len(c)


def main():
    n=16
    rho=F(4,5)
    c=candidates(n)
    feasible=[s for s in c if autocorrelation(s,1)==0]
    best,count=select_design(n,rho)
    patterns={'AABB':'A'*8+'B'*8,'ABAB':'AB'*8,'ABBA':'ABBA'*4,
              'PTM':''.join('A' if i.bit_count()%2==0 else 'B' for i in range(n)),
              'selected':best}
    rhos=[F(-1,2),F(0),F(3,10),rho,F(19,20)]
    tails=[F(0),F(1,10),F(1,2),F(9,10)]
    rows={}
    for k,s in patterns.items():
        rows[k]={'pattern':s,'moments':moments(s,3),'parity':parity(s),
                 'lag1':autocorrelation(s,1),'variance':{str(r):str(ar_variance(s,r)) for r in rhos},
                 'memory':{str(r):str(residual_memory(s,r)) for r in tails},
                 'variance_float':{str(r):float(ar_variance(s,r)) for r in rhos},
                 'memory_float':{str(r):float(residual_memory(s,r)) for r in tails}}
    out={'n':n,'balanced_count':len(balanced_patterns(n)), 'drift_parity_count':len(c),
         'lag1_zero_count':count,'feasible_patterns':{s:str(ar_variance(s,rho)) for s in feasible},
         'design_rho':str(rho),'rows':rows}
    Path(__file__).with_name('modulation-design-result.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out,indent=2))


if __name__=='__main__':
    main()
