"""Fixed common orthogonal subspace and causal projection error bound."""
import numpy as np
from kernel import features, validate
from recurrence import Memory


class ProjectedMemory(Memory):
    """Bound projection error in exact arithmetic, not FP roundoff.

    Basis must be fixed before the stream. No historical tokens retained.
    The existing cancellation heuristic is not a certified roundoff bound.
    """
    def __init__(self,d,m,a,w,u,eps=1e-9):
        u=np.asarray(u,dtype=np.complex128)
        if (u.ndim!=2 or u.shape[0]!=d or not 1<=u.shape[1]<=d
                or not np.isfinite(u).all()
                or not np.allclose(u.conj().T@u,np.eye(u.shape[1]),atol=1e-12,rtol=0)):
            raise ValueError('basis must have orthonormal columns')
        super().__init__(u.shape[1],m,a,w,eps)
        self.u=u.copy()
        self.residual=np.zeros(len(a))
        self.vmax=np.zeros(m)

    def step(self,q,k,v):
        qp=self.u.conj().T@q
        kp=self.u.conj().T@k
        qr=q-self.u@qp
        kr=k-self.u@kp
        fq=features(qp[None,:])[0]
        fk=features(kp[None,:])[0]
        self.state*=self.a[:,None,None]
        self.state+=fk[None,:,None]*np.r_[1.,v][None,None,:]
        self.mass*=self.a
        self.mass+=np.vdot(kp,kp).real
        self.residual*=self.a
        self.residual+=np.vdot(kr,kr).real
        self.vmax=np.maximum(self.vmax,np.abs(v))
        acc=fq@np.einsum('r,rfv->fv',self.w,self.state)
        scale=np.vdot(qp,qp).real*np.dot(self.w,self.mass)
        b=np.vdot(qr,qr).real*np.dot(self.w,self.residual)
        dp=acc[0]
        if (dp<0 or (scale>0 and dp<=128*np.finfo(float).eps*scale)
                or not np.isfinite(acc).all() or not np.isfinite(b)):
            return np.full_like(self.vmax,np.nan),np.full_like(self.vmax,np.inf),True
        y=acc[1:]/(dp+self.eps)
        delta=2*np.sqrt(dp)*np.sqrt(b)+b
        dlo=max(0.,np.sqrt(dp)-np.sqrt(b))**2
        cap=self.vmax+abs(y)
        bound=cap*min(1.,delta/(dlo+self.eps))
        return y,bound,False

    @property
    def state_bytes(self):
        return sum(x.nbytes for x in (self.state,self.mass,self.a,self.w,
                                     self.u,self.residual,self.vmax))


def projected_attention(q,k,v,a,w,u,eps=1e-9):
    validate(q,k,v,np.ones(len(q)),eps)
    mem=ProjectedMemory(q.shape[1],v.shape[1],a,w,u,eps)
    out=np.empty(v.shape,dtype=float)
    bound=np.empty_like(out)
    bad=0
    for i in range(len(q)):
        out[i],bound[i],flag=mem.step(q[i],k[i],v[i])
        bad+=flag
    return out,bound,{'guard_rows':int(bad),'state_bytes':mem.state_bytes,'rank':mem.u.shape[1]}
