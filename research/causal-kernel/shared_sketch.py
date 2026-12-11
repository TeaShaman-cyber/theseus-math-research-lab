"""One causal adaptive basis, with two-sided per-channel projection budgets."""
import numpy as np
from kernel import validate


def local_loss_budget(cov):
    """Spectral endpoints of C - P C P, dropping its last coordinate.

    C is PSD in exact arithmetic. Floating-point clipping and spectral
    calculations here are not a certified roundoff allowance.
    """
    c=np.maximum(cov[..., -1, -1].real,0.)
    b=np.linalg.norm(cov[..., :-1, -1],axis=-1)
    disc=np.hypot(c,2*b)
    ratio=np.divide(2*b,disc+c,out=np.zeros_like(b),where=disc+c>0)
    lower=b*ratio
    return lower,c+lower


class SharedMemory:
    def __init__(self,d,m,a,w,rank,eps=1e-9):
        if (d<1 or m<1 or not isinstance(rank,int) or not 1<=rank<=d
                or a.ndim!=1 or a.shape!=w.shape or not len(a)
                or not np.all((a>0)&(a<1)) or not np.all(np.isfinite(w)&(w>0))
                or not np.isfinite(eps) or eps<=0):
            raise ValueError('invalid shared sketch')
        self.a=a.copy()
        self.w=w.copy()
        self.eps=eps
        self.m=m
        self.rank=rank
        self.basis=np.eye(d,rank,dtype=complex)
        self.state=np.zeros((len(a),1+2*m,rank,rank),complex)
        self.lower=np.zeros((len(a),1+2*m))
        self.upper=np.zeros_like(self.lower)
        self.vmax=np.zeros(m)

    def _record_directional_loss(self,frame,rotated):
        pass

    def _mass_error(self,q):
        qnorm=np.vdot(q,q).real
        return qnorm*(self.w@self.lower),qnorm*(self.w@self.upper)

    def step(self,q,k,v):
        c=np.r_[1.,np.maximum(v,0),np.maximum(-v,0)]
        self.lower*=self.a[:,None]
        self.upper*=self.a[:,None]
        self.state*=self.a[:,None,None,None]
        r=self.rank
        if r==len(k):
            self.state+=c[None,:,None,None]*np.outer(k,k.conj())
        else:
            extended,_=np.linalg.qr(np.column_stack((self.basis,k)))
            lift=extended.conj().T@self.basis
            key=extended.conj().T@k
            cov=lift@self.state@lift.conj().T+c[None,:,None,None]*np.outer(key,key.conj())
            aggregate=np.einsum('r,rij->ij',self.w,cov[:,0])
            _,rot=np.linalg.eigh(aggregate)
            rot=rot[:,::-1]
            rotated=rot.conj().T@cov@rot
            low,high=local_loss_budget(rotated)
            self.lower+=low
            self.upper+=high
            self._record_directional_loss(extended@rot,rotated)
            self.basis=extended@rot[:,:r]
            self.state=rotated[...,:r,:r].copy()
        self.vmax=np.maximum(self.vmax,abs(v))
        qp=self.basis.conj().T@q
        mass=np.maximum(0.,np.einsum('i,rcij,j->rc',qp.conj(),self.state,qp).real)
        approx=self.w@mass
        err_lower,err_upper=self._mass_error(q)
        low=np.maximum(0.,approx-err_lower)
        high=approx+err_upper
        m=self.m
        nl=low[1:1+m]-high[1+m:]
        nu=high[1:1+m]-low[1+m:]
        dl=low[0]+self.eps
        du=high[0]+self.eps
        lo=np.maximum(-self.vmax,np.minimum(nl/dl,nl/du))
        hi=np.minimum(self.vmax,np.maximum(nu/dl,nu/du))
        if not np.all(np.isfinite(lo)&np.isfinite(hi)&(lo<=hi)):
            raise FloatingPointError('invalid computed shared sketch interval')
        return (lo+hi)*.5,lo,hi

    @property
    def state_bytes(self):
        return sum(x.nbytes for x in (self.basis,self.state,self.lower,self.upper,
                                     self.vmax,self.a,self.w))


def shared_attention(q,k,v,a,w,rank,eps=1e-9):
    validate(q,k,v,np.ones(len(q)),eps)
    mem=SharedMemory(q.shape[1],v.shape[1],a,w,rank,eps)
    y=np.empty(v.shape,dtype=float)
    lo=np.empty_like(y)
    hi=np.empty_like(y)
    for i in range(len(q)):
        y[i],lo[i],hi[i]=mem.step(q[i],k[i],v[i])
    return y,lo,hi,{'state_bytes':mem.state_bytes,'rank':rank,'method':'shared',
                    'modes':len(a)}
