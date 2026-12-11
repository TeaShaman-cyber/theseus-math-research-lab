"""Matched adaptive sketch and fixed subspace under a synthetic shift."""
import argparse
import json
from pathlib import Path
import time
import numpy as np
from adaptive_sketch import sketch_attention
from kernel import direct
from projection import projected_attention
from recurrence import power_mixture, recurrent_attention
from shared_sketch import shared_attention


def evaluate(y,lo,hi,ref):
    err=abs(y-ref).max(axis=1)
    rad=np.maximum(y-lo,hi-y).max(axis=1)
    if not np.all((lo<=ref+1e-10)&(ref<=hi+1e-10)):
        raise AssertionError('enclosure failure beyond comparison slack')
    return {'max_error':float(err.max()),'median_error':float(np.median(err)),
            'median_radius':float(np.median(rad)),
            'accepted_fraction':float(np.mean(rad<=.01)),
            'actual_fraction_within_tol':float(np.mean(err<=.01)),
            'false_accepts_observed':int(np.sum((rad<=.01)&(err>.01)))}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--leakage',type=float,required=True)
    args=parser.parse_args()
    seed=20261211
    rng=np.random.default_rng(seed)
    n,d,m=512,16,3
    u=np.linalg.qr(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))[0]

    def noise(shape):
        return (rng.normal(size=shape)+1j*rng.normal(size=shape))/np.sqrt(2)

    s=np.r_[np.ones(2),np.full(d-2,args.leakage)]
    cal=(noise((256,d))*s)@u.T
    learned,_,_=np.linalg.svd(cal.T,full_matrices=False)
    q0,k0=noise((n,d)),noise((n,d))
    v=rng.normal(size=(n,m))
    q,k=(q0*s)@u.T,(k0*s)@u.T
    shifted=np.r_[np.full(2,args.leakage),np.ones(2),np.full(d-4,args.leakage)]
    q[n//2:]=(q0[n//2:]*shifted)@u.T
    k[n//2:]=(k0[n//2:]*shifted)@u.T
    a,w=power_mixture(n,32.,1e-5)
    g=(a[None,:]**np.arange(n)[:,None])@w
    start=time.perf_counter()
    ref=direct(q,k,v,g)
    direct_time=time.perf_counter()-start
    start=time.perf_counter()
    full,fi=recurrent_attention(q,k,v,a,w)
    full_time=time.perf_counter()-start
    if fi['guard_rows']:
        raise AssertionError('unexpected full guard')
    rows=[]
    for r in (2,4,8):
        for method in ('fixed','truncate','fd','shared'):
            start=time.perf_counter()
            if method=='fixed':
                y,b,info=projected_attention(q,k,v,a,w,learned[:,:r])
                if info['guard_rows']:
                    raise AssertionError('unexpected fixed guard')
                lo,hi=y-b,y+b
            elif method=='shared':
                y,lo,hi,info=shared_attention(q,k,v,a,w,r)
            else:
                y,lo,hi,info=sketch_attention(q,k,v,a,w,r,method=method)
            elapsed=time.perf_counter()-start
            row={'rank':r,'method':method,'seconds_single_sample':elapsed,
                 'state_bytes':info['state_bytes'],
                 'state_ratio':fi['state_bytes']/info['state_bytes'],
                 'phases':{}}
            for label,sl in [('before',slice(0,n//2)),
                             ('early_after',slice(n//2,n//2+64)),
                             ('late_after',slice(n-128,n)),
                             ('all_after',slice(n//2,n))]:
                row['phases'][label]=evaluate(y[sl],lo[sl],hi[sl],ref[sl])
            rows.append(row)
            print(json.dumps(row),flush=True)
    result={'seed':seed,'n':n,'d':d,'m':m,'modes':len(a),'tau':32.,
            'eps':1e-9,'mixture_tolerance':1e-5,'leakage':args.leakage,
            'calibration_n':256,'tol':.01,'numpy':np.__version__,
            'direct_seconds_single_sample':direct_time,
            'full_seconds_single_sample':full_time,
            'full_state_bytes':fi['state_bytes'],
            'full_error':float(abs(full-ref).max()),'rows':rows}
    args.output.write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')


if __name__=='__main__':
    main()
