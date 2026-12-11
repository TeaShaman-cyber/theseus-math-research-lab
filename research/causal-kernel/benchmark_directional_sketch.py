"""Matched directional budget pilot with independent fixed calibration."""
import json
from pathlib import Path
import time
import numpy as np
from benchmark_adaptive_sketch import evaluate
from directional_sketch import directional_attention
from kernel import direct
from recurrence import power_mixture
from shared_sketch import shared_attention


def main():
    rows=[]
    for leakage in (.01,1.):
        rng=np.random.default_rng(20261211)
        n,d,m=512,16,3
        u=np.linalg.qr(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))[0]

        def noise(shape):
            return (rng.normal(size=shape)+1j*rng.normal(size=shape))/np.sqrt(2)

        s=np.r_[np.ones(2),np.full(d-2,leakage)]
        cal=(noise((256,d))*s)@u.T
        frame=np.linalg.svd(cal.T,full_matrices=False)[0]
        q0,k0=noise((n,d)),noise((n,d))
        v=rng.normal(size=(n,m))
        q,k=(q0*s)@u.T,(k0*s)@u.T
        shift=np.r_[np.full(2,leakage),np.ones(2),np.full(d-4,leakage)]
        q[n//2:]=(q0[n//2:]*shift)@u.T
        k[n//2:]=(k0[n//2:]*shift)@u.T
        a,w=power_mixture(n,32.,1e-5)
        g=(a[None,:]**np.arange(n)[:,None])@w
        ref=direct(q,k,v,g)
        for r in (2,4,8):
            y,lo,hi,info=shared_attention(q,k,v,a,w,r)
            for groups in ((2,14),(2,2,4,8),(1,)*16):
                start=time.perf_counter()
                yy,ll,hh,raw,di=directional_attention(q,k,v,a,w,r,frame,groups)
                elapsed=time.perf_counter()-start
                if not np.all((ll>=lo-1e-10)&(hh<=hi+1e-10)):
                    raise AssertionError('interval widened')
                row={'leakage':leakage,'rank':r,'groups':groups,'state_bytes':di['state_bytes'],
                     'baseline_state_bytes':info['state_bytes'],'seconds_single_sample':elapsed}
                for label,sl in [('before',slice(0,256)),('after',slice(256,512))]:
                    row[label]={'shared':evaluate(y[sl],lo[sl],hi[sl],ref[sl]),
                                'directional':evaluate(yy[sl],ll[sl],hh[sl],ref[sl]),
                                'raw_max_error':float(abs(raw[sl]-ref[sl]).max()),
                                'raw_fraction_within_tol':float(np.mean(abs(raw[sl]-ref[sl]).max(axis=1)<=.01))}
                rows.append(row)
                print(json.dumps(row),flush=True)
    Path('research/causal-kernel/directional-result.json').write_text(json.dumps(
        {'seed':20261211,'numpy':np.__version__,'n':512,'d':16,'m':3,'modes':28,
         'calibration_n':256,'rows':rows},indent=2,allow_nan=False)+'\n')


if __name__=='__main__':
    main()
