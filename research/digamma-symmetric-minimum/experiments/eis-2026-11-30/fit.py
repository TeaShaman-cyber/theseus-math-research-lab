"""Exploratory complex impedance comparison; fixed dataset and split."""
import hashlib
import itertools
import json
from pathlib import Path
import numpy as np
from scipy.optimize import least_squares, nnls
from scipy.special import loggamma
import scipy
import platform

FILES = ['dlc.json','ht_pem.json','li_ion_a123.json','li_ion_panasonic.json','rfb.json','rlc_circuit.json']
FAMILIES = ('rc','two_rc','cole_cole','cole_davidson','gamma')
def read(name, meta):
    if name not in FILES:
        raise ValueError("unregistered spectrum")
    p=Path(name); raw=p.read_bytes()
    item=next(x for x in meta['files'] if x['key']==name)
    expected = {name: digest for digest, name in
                (line.split() for line in Path("SHA256SUMS").read_text().splitlines())}
    actual = hashlib.sha256(raw).hexdigest()
    if len(raw) != item["size"] or actual != expected[name]:
        raise ValueError("spectrum identity mismatch")
    r=json.loads(raw)
    f=np.array(r['f'],float); z=np.array(r['z_real'],float)+1j*np.array(r['z_imag'],float)
    assert f.ndim==1 and f.shape==z.shape and np.all(np.isfinite(f)) and np.all(np.isfinite(z)) and np.all(f>0) and np.all(abs(z)>0) and len(np.unique(f))==len(f)
    order=np.argsort(f)
    return 2*np.pi*f[order],z[order],hashlib.sha256(raw).hexdigest()

def kernels(kind,w,p):
    t=np.exp(p[0]); x=1j*w*t
    if kind=='rc': return [1/(1+x)]
    if kind=='two_rc': return [1/(1+x),1/(1+1j*w*np.exp(p[1]))]
    if kind=='cole_cole': return [1/(1+x**p[1])]
    if kind=='cole_davidson': return [(1+x)**(-p[1])]
    a=p[1]; c=.5-a
    # t is slowest pole time tau/a, not gamma scale tau.
    x=x*a
    return [np.exp(loggamma(a+x)-loggamma(c+x)-loggamma(a)+loggamma(c))]

def design(kind,w,p,ws):
    return np.stack([np.ones_like(w),1j*w/ws,*kernels(kind,w,p)],axis=1)
def matrix(x,z):
    x=x/abs(z)[:,None]
    return np.concatenate([x.real,x.imag])
def target(z):
    v=z/abs(z)
    return np.r_[v.real,v.imag]
def fit(kind,w,z):
    ws=np.exp(np.mean(np.log(w)))
    lo,hi=np.log(1/w.max())-np.log(100),np.log(1/w.min())+np.log(100)
    ts=np.linspace(np.log(1/w.max()),np.log(1/w.min()),5)
    shapes=(.02,.08,.15,.22,.249) if kind=='gamma' else (.15,.45,.75,.99)
    if kind=='rc': starts=[(t,) for t in ts]; bounds=([lo],[hi])
    elif kind=='two_rc': starts=list(itertools.combinations(ts,2));bounds=([lo,lo],[hi,hi])
    else:
        starts=list(itertools.product(ts,shapes))
        bounds=([lo,.005 if kind=='gamma' else .05],[hi,.2499 if kind=='gamma' else 1.])
    best=None; n_ok=0
    for p0 in starts:
        y=target(z)
        mat=matrix(design(kind,w,p0,ws),z)
        c0=nnls(mat,y)[0]
        n=len(p0)
        def residual(q):
            return matrix(design(kind,w,q[:n],ws),z)@q[n:]-y
        result=least_squares(residual,np.r_[p0,c0],bounds=(np.r_[bounds[0],np.zeros(len(c0))],np.r_[bounds[1],np.full(len(c0),np.inf)]),max_nfev=600,ftol=1e-10,xtol=1e-10,gtol=1e-10)
        if not result.success:continue
        n_ok+=1
        score=float(np.mean(abs(residual(result.x).reshape(2,-1)[0]+1j*residual(result.x).reshape(2,-1)[1])**2))
        if best is None or score<best[0]: best=(score,result.x)
    if best is None: raise RuntimeError(kind+' no converged fit')
    score,q=best
    return q[:n],q[n:],ws,n_ok,len(starts),score
def metrics(pred,z):
    e=pred-z
    return {'relative_rmse':float(np.sqrt(np.mean(abs(e/z)**2))), 'rmse_ohm':float(np.sqrt(np.mean(abs(e)**2))), 'phase_rmse_deg':float(np.sqrt(np.mean(np.angle(pred/z)**2))*180/np.pi)}

def main():
    meta=json.loads(Path('metadata.json').read_text())
    out={'doi':'10.5281/zenodo.10794584','runtime':{'python':platform.python_version(),'numpy':np.__version__,'scipy':scipy.__version__},'spectra':{}}
    for name in FILES:
        w,z,sha=read(name,meta)
        test=np.arange(len(w))%3==2
        report={'n':len(w),'n_train':int(sum(~test)),'n_holdout':int(sum(test)),'f_hz':[float(w.min()/2/np.pi),float(w.max()/2/np.pi)],'sha256':sha,'models':{}}
        for kind in FAMILIES:
            p,c,ws,n_ok,n_starts,score=fit(kind,w[~test],z[~test])
            pred=design(kind,w,p,ws)@c
            report['models'][kind]={'nonlinear':p.tolist(),'linear_ohm':c.tolist(),'inductance_H':float(c[1]/ws),'converged':n_ok,'starts':n_starts,'train':metrics(pred[~test],z[~test]),'holdout':metrics(pred[test],z[test])}
        out['spectra'][name]=report
        print(name,len(w),{k:round(100*v['holdout']['relative_rmse'],4) for k,v in report['models'].items()},flush=True)
    Path('results.json').write_text(json.dumps(out,indent=2,allow_nan=False))
if __name__=='__main__':main()
