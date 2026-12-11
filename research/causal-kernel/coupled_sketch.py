"""Centered signed-channel loss budgets for normalized shared attention."""
import numpy as np
from directional_sketch import DirectionalMemory
from kernel import validate


def signed_loss_budget(cov):
    c=cov[..., -1,-1].real
    b=np.linalg.norm(cov[..., :-1,-1],axis=-1)
    disc=np.hypot(c,2*b)
    den=disc+abs(c)
    small=b*np.divide(2*b,den,out=np.zeros_like(b),where=den>0)
    return np.maximum(-c,0.)+small,np.maximum(c,0.)+small


class CoupledMemory(DirectionalMemory):
    """Fixed anchors for E_N - z E_D; exact-arithmetic compression bounds."""
    def __init__(self,d,m,a,w,rank,frame,groups,anchors,eps=1e-9):
        super().__init__(d,m,a,w,rank,frame,groups,eps)
        self.anchors=np.asarray(anchors,dtype=float).copy()
        if (self.anchors.ndim!=1 or len(self.anchors)<2
                or not np.isfinite(self.anchors).all()
                or not np.all(np.diff(self.anchors)>0)):
            raise ValueError('invalid fixed anchors')
        shape=(len(a),m,len(self.anchors))
        self.anchor_lower=np.zeros(shape)
        self.anchor_upper=np.zeros(shape)
        self.anchor_block=np.zeros(shape+(len(groups),len(groups)))
        self.inconsistent_coordinates=0

    def _record_directional_loss(self,frame,rotated):
        super()._record_directional_loss(frame,rotated)
        m=self.m
        centered=(rotated[:,1:1+m,None]-rotated[:,1+m:,None]
                  -self.anchors[None,None,:,None,None]*rotated[:,0,None,None])
        low,high=signed_loss_budget(centered)
        self.anchor_lower*=self.a[:,None,None]
        self.anchor_upper*=self.a[:,None,None]
        self.anchor_lower+=low
        self.anchor_upper+=high
        f=self.frame.conj().T@frame
        e=f[:,-1]
        b=np.einsum('di,rcai->rcad',f[:,:-1],centered[...,:-1,-1])
        c=abs(centered[...,-1,-1].real)
        en=np.array([np.linalg.norm(e[g]) for g in self.groups])
        bn=np.stack([np.linalg.norm(b[...,g],axis=-1) for g in self.groups],axis=-1)
        self.anchor_block*=self.a[:,None,None,None,None]
        self.anchor_block+=bn[..., :,None]*en+en[:,None]*bn[...,None,:]+c[...,None,None]*np.outer(en,en)

    def step(self,q,k,v):
        _,lo,hi=super().step(q,k,v)
        baseline_lo,baseline_hi=lo.copy(),hi.copy()
        qp=self.basis.conj().T@q
        mass=self.w@np.maximum(0.,np.einsum('i,rcij,j->rc',qp.conj(),self.state,qp).real)
        m=self.m
        num=mass[1:1+m]-mass[1+m:]
        den=mass[0]+self.eps
        el,eu=self._mass_error(q)
        dl=max(0.,mass[0]-el[0])+self.eps
        du=den+eu[0]
        qnorm=np.vdot(q,q).real
        al=qnorm*np.einsum('r,rma->ma',self.w,self.anchor_lower)
        au=qnorm*np.einsum('r,rma->ma',self.w,self.anchor_upper)
        coord=self.frame.conj().T@q
        z=np.array([np.linalg.norm(coord[g]) for g in self.groups])
        ab=np.einsum('r,i,rmaij,j->ma',self.w,z,self.anchor_block,z)
        al=np.minimum(al,ab)
        au=np.minimum(au,ab)
        f=num[:,None]-self.anchors*den
        fl,fu=f-al,f+au
        lo=np.maximum(lo,np.max(self.anchors+np.minimum(fl/dl,fl/du),axis=1))
        hi=np.minimum(hi,np.min(self.anchors+np.maximum(fu/dl,fu/du),axis=1))
        # Affine interpolation is valid for interior centers, not extrapolation.
        raw=num/den
        for j,t in enumerate(raw):
            if self.anchors[0]<=t<=self.anchors[-1]:
                low=np.interp(t,self.anchors,al[j])
                high=np.interp(t,self.anchors,au[j])
                # Keep the actual floating-point affine residual rather than assuming zero.
                residual=num[j]-t*den
                flj,fuj=residual-low,residual+high
                lo[j]=max(lo[j],t+min(flj/dl,flj/du))
                hi[j]=min(hi[j],t+max(fuj/dl,fuj/du))
        # A floating-point intersection can be empty, even in an exact-rank
        # case. Do not repair by swapping endpoints or claim a certificate.
        # Discard the new constraint on that coordinate and count the event.
        bad=~(np.isfinite(lo)&np.isfinite(hi)&(lo<=hi))
        self.inconsistent_coordinates+=int(np.sum(bad))
        lo=np.where(bad,baseline_lo,lo)
        hi=np.where(bad,baseline_hi,hi)
        return (lo+hi)*.5,lo,hi

    @property
    def state_bytes(self):
        return super().state_bytes+sum(x.nbytes for x in (
            self.anchors,self.anchor_lower,self.anchor_upper,self.anchor_block))


def coupled_attention(q,k,v,a,w,rank,frame,groups,anchors,eps=1e-9):
    validate(q,k,v,np.ones(len(q)),eps)
    mem=CoupledMemory(q.shape[1],v.shape[1],a,w,rank,frame,groups,anchors,eps)
    y=np.empty_like(v,dtype=float)
    lo=np.empty_like(y)
    hi=np.empty_like(y)
    for i in range(len(q)):
        y[i],lo[i],hi[i]=mem.step(q[i],k[i],v[i])
    return y,lo,hi,{'state_bytes':mem.state_bytes,'rank':rank,
                    'groups':groups,'anchors':anchors,
                    'inconsistent_coordinates':mem.inconsistent_coordinates}
