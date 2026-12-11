"""Bounded CPU benchmark of identical generic causal kernel, no model training."""
import argparse
import json
import statistics
import time
from pathlib import Path
import numpy as np
from kernel import direct, fft_attention


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path,required=True)
    args=p.parse_args()
    r={'numpy':np.__version__,'seed':20261211,'value_dim':8,'tile':128,'feature_block':16,'rows':[]}
    for d in (4,16,32):
        for n in (256,1024,4096):
            rng=np.random.default_rng(r['seed'])
            q=(rng.normal(size=(n,d))+1j*rng.normal(size=(n,d)))/np.sqrt(2*d)
            k=(rng.normal(size=(n,d))+1j*rng.normal(size=(n,d)))/np.sqrt(2*d)
            v=rng.normal(size=(n,8))
            g=1/(1+np.arange(n)/128)**2
            ref=direct(q,k,v,g)
            out,info=fft_attention(q,k,v,g)
            err=float(np.max(np.abs(out-ref)))
            if err>1e-10:
                raise AssertionError('reference mismatch')
            times={'direct':[],'fft':[]}
            for i in range(3):
                for name in (('direct','fft') if i%2==0 else ('fft','direct')):
                    start=time.perf_counter()
                    if name=='direct':
                        direct(q,k,v,g)
                    else:
                        fft_attention(q,k,v,g)
                    times[name].append(time.perf_counter()-start)
            row={'n':n,'d':d,**info,'direct_tile_pair_cells':min(128,n)*n,'max_abs_error':err,'samples':times,
                 'median_seconds':{k:statistics.median(v) for k,v in times.items()}}
            r['rows'].append(row)
            print(n,d,row['median_seconds'],err,info['fallback_rows'],flush=True)
    args.output.write_text(json.dumps(r,indent=2,allow_nan=False)+'\n')


if __name__=='__main__':
    main()
