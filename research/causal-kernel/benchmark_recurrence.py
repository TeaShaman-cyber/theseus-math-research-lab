"""CPU pilot for power-law attention with bounded recurrent state."""
import argparse
import json
import statistics
import time
from pathlib import Path
import numpy as np
from kernel import direct, fft_attention
from recurrence import power_mixture, recurrent_attention


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path,required=True)
    args=p.parse_args()
    r={'numpy':np.__version__,'seed':20261211,'tau':128.,'tol':1e-5,'m':8,'rows':[]}
    for n in (1024,4096,16384):
        start=time.perf_counter()
        a,w=power_mixture(n,r['tau'],r['tol'])
        setup=time.perf_counter()-start
        lag=np.arange(n)
        g=(1+lag/r['tau'])**-2
        gh=(a[None,:]**lag[:,None])@w
        delta=float(np.max(abs(gh/g-1)))
        for d in (4,16) if n==16384 else (4,16,32):
            rng=np.random.default_rng(r['seed'])
            q=(rng.normal(size=(n,d))+1j*rng.normal(size=(n,d)))/np.sqrt(2*d)
            k=(rng.normal(size=(n,d))+1j*rng.normal(size=(n,d)))/np.sqrt(2*d)
            v=rng.normal(size=(n,r['m']))
            ref=direct(q,k,v,g)
            out,info=recurrent_attention(q,k,v,a,w)
            bound=2*delta/(1-delta)*float(np.max(abs(v)))
            error=float(np.max(abs(ref-out)))
            if info['guard_rows'] or not np.isfinite(error) or error>bound+1e-10:
                raise AssertionError('approximation check failed')
            times={name:[] for name in ('direct','fft','recurrent')}
            functions={'direct':lambda:direct(q,k,v,g),'fft':lambda:fft_attention(q,k,v,g),'recurrent':lambda:recurrent_attention(q,k,v,a,w)}
            for i in range(3):
                order=list(times)
                for name in order[i:]+order[:i]:
                    start=time.perf_counter();functions[name]();times[name].append(time.perf_counter()-start)
            row={'n':n,'d':d,**info,'relative_kernel_error':delta,'max_abs_output_error':error,'exact_arithmetic_bound':bound,'setup_seconds':setup,'samples':times,'medians':{k:statistics.median(v) for k,v in times.items()}}
            r['rows'].append(row)
            print(n,d,len(a),delta,error,info['state_bytes'],row['medians'],flush=True)
    args.output.write_text(json.dumps(r,indent=2,allow_nan=False)+'\n')


if __name__=='__main__':
    main()
