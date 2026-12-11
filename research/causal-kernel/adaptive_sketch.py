"""Decayed positive Gram sketches with accumulated spectral loss budgets."""
import numpy as np
from kernel import validate


class SketchMemory:
    """Independent sketches for denominator and positive/negative value channels.

    Bounds hold in exact arithmetic; SVD and interval endpoints here are FP64.
    Neither an actual rounding-error budget nor an outward-rounded certificate.
    """
    def __init__(self,d,m,a,w,rank,eps=1e-9,method='truncate'):
        if (d<1 or m<1 or not isinstance(rank,int) or not 1<=rank<=d
                or a.ndim!=1 or a.shape!=w.shape or not len(a)
                or not np.all((a>0)&(a<1)) or not np.all(np.isfinite(w)&(w>0))
                or not np.isfinite(eps) or eps<=0 or method not in ('truncate','fd')):
            raise ValueError('invalid sketch')
        self.a=a.copy()
        self.w=w.copy()
        self.eps=eps
        self.m=m
        self.rank=rank
        self.method=method
        self.factors=np.zeros((len(a),1+2*m,rank,d),complex)
        self.rho=np.zeros((len(a),1+2*m))
        self.vmax=np.zeros(m)

    def step(self,q,k,v):
        c=np.r_[1.,np.maximum(v,0),np.maximum(-v,0)]
        upper=self.factors*np.sqrt(self.a)[:,None,None,None]
        row=np.broadcast_to(np.sqrt(c)[None,:,None,None]*k.conj()[None,None,None,:],
                            upper.shape[:-2]+(1,len(k)))
        _,s,vh=np.linalg.svd(np.concatenate((upper,row),axis=-2),full_matrices=False)
        eig=s*s
        r=self.rank
        delta=eig[...,r] if eig.shape[-1]>r else np.zeros_like(self.rho)
        retained=s[...,:r] if self.method=='truncate' else np.sqrt(
            np.maximum(eig[...,:r]-delta[...,None],0.))
        self.factors=retained[...,None]*vh[...,:r,:]
        self.rho=self.a[:,None]*self.rho+delta
        self.vmax=np.maximum(self.vmax,np.abs(v))
        low=self.w@np.sum(abs(self.factors@q)**2,axis=-1)
        high=low+np.vdot(q,q).real*(self.w@self.rho)
        m=self.m
        nl=low[1:1+m]-high[1+m:]
        nu=high[1:1+m]-low[1+m:]
        dl=low[0]+self.eps
        du=high[0]+self.eps
        lo=np.maximum(-self.vmax,np.minimum(nl/dl,nl/du))
        hi=np.minimum(self.vmax,np.maximum(nu/dl,nu/du))
        # In finite precision, inconsistency or overflow must not be hidden.
        if not np.all(np.isfinite(lo)&np.isfinite(hi)&(lo<=hi)):
            raise FloatingPointError('invalid computed sketch interval')
        return (lo+hi)*.5,lo,hi

    @property
    def state_bytes(self):
        return sum(x.nbytes for x in (self.factors,self.rho,self.vmax,self.a,self.w))


def sketch_attention(q,k,v,a,w,rank,eps=1e-9,method='truncate'):
    validate(q,k,v,np.ones(len(q)),eps)
    mem=SketchMemory(q.shape[1],v.shape[1],a,w,rank,eps,method)
    y=np.empty(v.shape,dtype=float)
    lo=np.empty_like(y)
    hi=np.empty_like(y)
    for i in range(len(q)):
        y[i],lo[i],hi[i]=mem.step(q[i],k[i],v[i])
    return y,lo,hi,{'state_bytes':mem.state_bytes,'rank':rank,'method':method,
                    'modes':len(a)}
