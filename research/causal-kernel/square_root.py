"""Streaming Gram factors with positive and negative value channels."""
import numpy as np
from kernel import validate


class SquareRootMemory:
    def __init__(self,d,m,a,w,eps=1e-9):
        if (d<1 or m<1 or a.ndim!=1 or a.shape!=w.shape or not len(a)
                or not np.all((a>0)&(a<1)) or not np.all(np.isfinite(w)&(w>0))
                or not np.isfinite(eps) or eps<=0):
            raise ValueError('invalid memory')
        self.a=a.copy()
        self.w=w.copy()
        self.eps=eps
        self.m=m
        self.factors=np.zeros((len(a),1+2*m,d,d),dtype=np.complex128)

    def step(self,q,k,v):
        c=np.r_[1.,np.maximum(v,0),np.maximum(-v,0)]
        upper=self.factors*np.sqrt(self.a)[:,None,None,None]
        row=np.broadcast_to(np.sqrt(c)[None,:,None,None]*k.conj()[None,None,None,:],
                            upper.shape[:-2]+(1,len(k)))
        self.factors=np.linalg.qr(np.concatenate((upper,row),axis=-2),mode='r')
        amp=self.factors@q
        mass=self.w@np.sum(np.abs(amp)**2,axis=-1)
        return (mass[1:1+self.m]-mass[1+self.m:])/(mass[0]+self.eps)


def square_root_attention(q,k,v,a,w,eps=1e-9):
    validate(q,k,v,np.ones(len(q)),eps)
    mem=SquareRootMemory(q.shape[1],v.shape[1],a,w,eps)
    out=np.empty(v.shape,dtype=float)
    for i in range(len(q)):
        out[i]=mem.step(q[i],k[i],v[i])
    return out,{'state_bytes':mem.factors.nbytes+mem.a.nbytes+mem.w.nbytes,'modes':len(a)}
