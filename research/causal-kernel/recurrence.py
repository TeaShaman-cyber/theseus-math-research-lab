"""Positive exponential approximation of the independent power-law envelope."""
import numpy as np
from kernel import features, validate


def power_mixture(n,tau,tol):
    """Construct positive decays; check every integer lag of declared horizon.

    Float64 numerical check, not an interval certificate or continuous bound.
    """
    if n<1 or not np.isfinite(tau) or tau<=0 or not 1e-12<=tol<1:
        raise ValueError('invalid horizon, scale or tolerance')
    lo=np.log(np.sqrt(tol/8)/(1+(n-1)/tau))
    hi=np.log(40.)
    for h in (1.,.75,.5,.375,.25,.125):
        s=np.exp(np.arange(lo,hi+h,h))
        w=h*s*s*np.exp(-s)
        a=np.exp(-s/tau)
        keep=(a>0)&(a<1)&(w>0)
        a,w=a[keep],w[keep]
        if not len(a):
            continue
        error=0.
        for start in range(0,n,4096):
            lag=np.arange(start,min(start+4096,n))
            error=max(error,float(np.max(abs((a[None,:]**lag[:,None])@w*(1+lag/tau)**2-1))))
        if error<=tol:
            return a,w
    raise ValueError('requested accuracy not met')


class Memory:
    """Per-token state, no stored keys or values; guard reports cancellation."""
    def __init__(self,d,m,a,w,eps=1e-9):
        if (d<1 or m<1 or a.ndim!=1 or a.shape!=w.shape or not len(a)
                or not np.all((a>0)&(a<1)) or not np.all(np.isfinite(w)&(w>0))
                or not np.isfinite(eps) or eps<=0):
            raise ValueError('invalid memory')
        self.a=a.copy()
        self.w=w.copy()
        self.eps=eps
        self.state=np.zeros((len(a),d*d,m+1))
        self.mass=np.zeros(len(a))

    def step(self,q,k,v):
        fq=features(q[None,:])[0]
        fk=features(k[None,:])[0]
        self.state*=self.a[:,None,None]
        self.state+=fk[None,:,None]*np.r_[1.,v][None,None,:]
        self.mass*=self.a
        self.mass+=np.vdot(k,k).real
        combined=np.einsum('r,rfv->fv',self.w,self.state)
        acc=fq@combined
        scale=np.vdot(q,q).real*np.dot(self.w,self.mass)
        bad=bool(acc[0]<=128*np.finfo(float).eps*scale or not np.isfinite(acc).all())
        return (np.full(len(v),np.nan) if bad else acc[1:]/(acc[0]+self.eps)),bad


def recurrent_attention(q,k,v,a,w,eps=1e-9):
    validate(q,k,v,np.ones(len(q)),eps)
    mem=Memory(q.shape[1],v.shape[1],a,w,eps)
    out=np.empty(v.shape,dtype=float)
    bad=0
    for i in range(len(q)):
        out[i],flag=mem.step(q[i],k[i],v[i])
        bad+=flag
    return out,{'guard_rows':int(bad),'state_bytes':mem.state.nbytes+mem.mass.nbytes+mem.a.nbytes+mem.w.nbytes,'modes':len(a)}
