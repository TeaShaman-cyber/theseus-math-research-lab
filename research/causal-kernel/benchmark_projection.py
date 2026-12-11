"""Fixed-basis projection pilot with independent full causal reference."""
import argparse
import json
from pathlib import Path
import statistics
import time
import numpy as np
from kernel import direct
from recurrence import power_mixture,recurrent_attention
from projection import projected_attention


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    seed=20261211
    rng=np.random.default_rng(seed)
    n,d,m=2048,32,8
    u=np.linalg.qr(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))[0]
    a,w=power_mixture(n,128.,1e-5)
    g=(a[None,:]**np.arange(n)[:,None])@w
    q0=(rng.normal(size=(n,d))+1j*rng.normal(size=(n,d)))/np.sqrt(2)
    k0=(rng.normal(size=(n,d))+1j*rng.normal(size=(n,d)))/np.sqrt(2)
    v=rng.normal(size=(n,m))
    rows=[]
    for leakage in (0.,.01,.1,1.):
        weights=np.r_[np.ones(4),np.full(d-4,leakage)]
        q=(q0*weights)@u.T
        k=(k0*weights)@u.T
        ref=direct(q,k,v,g)
        full,fi=recurrent_attention(q,k,v,a,w)
        if fi['guard_rows']:
            raise AssertionError('unexpected full guard')
        for r in (4,8,16):
            basis=u[:,:r]
            y,b,info=projected_attention(q,k,v,a,w,basis)
            if info['guard_rows']:
                raise AssertionError('unexpected projected guard')
            error=abs(y-ref)
            if not np.all(error<=b+1e-11):
                raise AssertionError('projection bound violated')
            row={'leakage_amplitude':leakage,'rank':r,
                 'max_abs_error':float(error.max()),'mean_abs_error':float(error.mean()),
                 'max_bound':float(b.max()),'median_row_bound':float(np.median(b.max(axis=1))),
                 'fraction_rows_bound_le_0_01':float(np.mean(b.max(axis=1)<=.01)),
                 'fraction_rows_error_le_0_01':float(np.mean(error.max(axis=1)<=.01)),
                 'full_state_bytes':fi['state_bytes'],'projected_state_bytes':info['state_bytes'],
                 'state_ratio':fi['state_bytes']/info['state_bytes'],
                 'full_reference_error':float(abs(full-ref).max())}
            if leakage==.01 and r in (4,16):
                funcs={'full':lambda:recurrent_attention(q,k,v,a,w),
                       'projected':lambda:projected_attention(q,k,v,a,w,basis),
                       'direct':lambda:direct(q,k,v,g)}
                samples={name:[] for name in funcs}
                for j in range(3):
                    order=list(funcs)
                    for name in order[j:]+order[:j]:
                        start=time.perf_counter()
                        funcs[name]()
                        samples[name].append(time.perf_counter()-start)
                row['samples']=samples
                row['medians']={name:statistics.median(t) for name,t in samples.items()}
            rows.append(row)
            print(row,flush=True)
    result={'seed':seed,'numpy':np.__version__,'n':n,'d':d,'m':m,'modes':len(a),
            'tau':128.,'mixture_tolerance':1e-5,'eps':1e-9,'rows':rows}
    args.output.write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')


if __name__=='__main__':
    main()
