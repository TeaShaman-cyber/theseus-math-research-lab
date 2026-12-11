"""Matched CPU comparison and near-null stress of recurrent Gram factors."""
import argparse
import json
from pathlib import Path
import statistics
import time
import numpy as np
from kernel import direct
from recurrence import power_mixture,recurrent_attention
from square_root import square_root_attention


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    result={'numpy':np.__version__,'seed':20261212,'random':[],'near_null':[]}
    for n,d,m in ((128,4,8),(512,4,8),(2048,4,8),(512,16,8)):
        rng=np.random.default_rng(result['seed'])
        q=(rng.normal(size=(n,d))+1j*rng.normal(size=(n,d)))/np.sqrt(2*d)
        k=(rng.normal(size=(n,d))+1j*rng.normal(size=(n,d)))/np.sqrt(2*d)
        v=rng.normal(size=(n,m))
        a,w=power_mixture(n,128.,1e-5)
        g=(a[None,:]**np.arange(n)[:,None])@w
        ref=direct(q,k,v,g)
        old,oi=recurrent_attention(q,k,v,a,w)
        new,ni=square_root_attention(q,k,v,a,w)
        if oi['guard_rows'] or not np.isfinite(new).all():
            raise AssertionError('unexpected random failure')
        times={'direct':[],'feature':[],'qr':[]}
        funcs={'direct':lambda:direct(q,k,v,g),
               'feature':lambda:recurrent_attention(q,k,v,a,w),
               'qr':lambda:square_root_attention(q,k,v,a,w)}
        for i in range(3):
            order=list(times)
            for name in order[i:]+order[:i]:
                start=time.perf_counter()
                funcs[name]()
                times[name].append(time.perf_counter()-start)
        row={'n':n,'d':d,'m':m,'modes':len(a),
             'feature_bytes':oi['state_bytes'],'qr_bytes':ni['state_bytes'],
             'feature_error':float(np.max(abs(old-ref))),
             'qr_error':float(np.max(abs(new-ref))),
             'samples':times,'medians':{name:statistics.median(t) for name,t in times.items()}}
        result['random'].append(row)
        print(row,flush=True)
    n=256
    q=np.tile([1.,1.],(n,1)).astype(complex)
    v=np.column_stack((np.sin(np.arange(n)),np.cos(np.arange(n)),np.ones(n)))
    a,w=power_mixture(n,128.,1e-5)
    g=(a[None,:]**np.arange(n)[:,None])@w
    for perturb in (1e-4,1e-6,1e-8,1e-10,1e-12,1e-14,0.):
        k=np.tile([1.,-1.+perturb],(n,1)).astype(complex)
        for eps in (1e-9,1e-24,1e-32):
            ref=direct(q,k,v,g,eps=eps)
            old,oi=recurrent_attention(q,k,v,a,w,eps=eps)
            new,_=square_root_attention(q,k,v,a,w,eps=eps)
            mask=np.isfinite(old)
            row={'perturb':perturb,'eps':eps,'feature_guard_rows':oi['guard_rows'],
                 'feature_error':float(np.max(abs(old[mask]-ref[mask]))) if mask.any() else None,
                 'qr_error':float(np.max(abs(new-ref))),
                 'reference_max':float(np.max(abs(ref))),
                 'qr_output_max':float(np.max(abs(new)))}
            result['near_null'].append(row)
            print(row,flush=True)
    args.output.write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')


if __name__=='__main__':
    main()
