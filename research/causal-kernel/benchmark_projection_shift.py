"""Independent calibration and a deliberate distribution shift."""
import argparse
import json
from pathlib import Path
import numpy as np
from kernel import direct
from recurrence import power_mixture
from projection import projected_attention
from square_root import square_root_attention


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    seed=20261211
    rng=np.random.default_rng(seed)
    n,d,m=2048,32,8
    u=np.linalg.qr(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))[0]
    def noise(shape):
        return (rng.normal(size=shape)+1j*rng.normal(size=shape))/np.sqrt(2)
    s=np.r_[np.ones(4),np.full(d-4,.01)]
    calibration=(noise((512,d))*s)@u.T
    # SVD of column-oriented samples, not evaluation or future samples.
    learned,_,_=np.linalg.svd(calibration.T,full_matrices=False)
    q0,k0=noise((n,d)),noise((n,d))
    v=rng.normal(size=(n,m))
    q,k=(q0*s)@u.T,(k0*s)@u.T
    # Shift active subspace to the next four orthogonal directions.
    shifted=np.r_[np.full(4,.01),np.ones(4),np.full(d-8,.01)]
    q[n//2:]=(q0[n//2:]*shifted)@u.T
    k[n//2:]=(k0[n//2:]*shifted)@u.T
    a,w=power_mixture(n,128.,1e-5)
    g=(a[None,:]**np.arange(n)[:,None])@w
    ref=direct(q,k,v,g)
    # Independent positive-factor reference on prefix, same envelope.
    qr,qi=square_root_attention(q[:64],k[:64],v[:64],a,w)
    qr_error=float(abs(qr-ref[:64]).max())
    rows=[]
    for r in (4,8,16):
        basis=learned[:,:r]
        y,b,info=projected_attention(q,k,v,a,w,basis)
        if info['guard_rows'] or not np.all(abs(y-ref)<=b+1e-11):
            raise AssertionError('unexpected projection failure')
        for label,sl in [('before',slice(0,n//2)),('after',slice(n//2,n))]:
            error=abs(y[sl]-ref[sl]).max(axis=1)
            bound=b[sl].max(axis=1)
            row={'rank':r,'phase':label,
                 'max_error':float(error.max()),'median_error':float(np.median(error)),
                 'median_bound':float(np.median(bound)),
                 'accepted_fraction':float(np.mean(bound<=.01)),
                 'actual_fraction_within_tol':float(np.mean(error<=.01)),
                 'false_accepts_observed':int(np.sum((bound<=.01)&(error>.01))),
                 'state_bytes':info['state_bytes']}
            rows.append(row)
            print(row,flush=True)
    result={'seed':seed,'n':n,'d':d,'m':m,'calibration_n':512,'tol':.01,
            'modes':len(a),'qr_prefix_length':64,'qr_prefix_error':qr_error,
            'qr_state_bytes':qi['state_bytes'],'numpy':np.__version__,'rows':rows}
    args.output.write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')
    print('QR prefix',qr_error,qi,flush=True)


if __name__=='__main__':
    main()
