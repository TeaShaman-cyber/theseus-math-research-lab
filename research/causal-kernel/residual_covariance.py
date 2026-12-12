"""Real directional residual covariance, using discounted FD loss accounting."""
import numpy as np


class CovarianceBudget:
    """One positive channel per decay, not a full attention sketch.

    Spectral loss bounds are exact-arithmetic statements, not FP certificates.
    """
    def __init__(self,d,a,w,rank):
        if (not isinstance(rank,int) or not 1<=rank<=d or a.ndim!=1
                or a.shape!=w.shape or not len(a) or not np.all((a>0)&(a<1))
                or not np.all(np.isfinite(w)&(w>0))):
            raise ValueError('invalid covariance budget')
        self.a=a.copy()
        self.w=w.copy()
        self.rank=rank
        self.factors=np.zeros((len(a),rank,d))
        self.rho=np.zeros(len(a))

    def step(self,q,k):
        old=self.factors*np.sqrt(self.a)[:,None,None]
        row=np.broadcast_to(k,(len(self.a),1,len(k)))
        _,s,vh=np.linalg.svd(np.concatenate((old,row),axis=1),full_matrices=False)
        eig=s*s
        r=self.rank
        delta=eig[:,r] if eig.shape[1]>r else np.zeros_like(self.rho)
        self.factors=np.sqrt(np.maximum(eig[:,:r]-delta[:,None],0))[:,:,None]*vh[:,:r]
        self.rho=self.a*self.rho+delta
        lower=self.w@np.sum((self.factors@q)**2,axis=1)
        upper=lower+(q@q)*(self.w@self.rho)
        return lower,upper

    @property
    def state_bytes(self):
        return sum(x.nbytes for x in (self.factors,self.rho,self.a,self.w))


def covariance_budget(q,k,a,w,rank):
    mem=CovarianceBudget(q.shape[1],a,w,rank)
    lo=np.empty(len(q))
    hi=np.empty_like(lo)
    for i in range(len(q)):
        lo[i],hi[i]=mem.step(q[i],k[i])
    return lo,hi,mem.state_bytes


def centered_variance_bound(dp,b,var,cap,eps):
    """Bound normalized output using the approximate weighted value variance."""
    low=np.maximum(0.,np.sqrt(dp)-np.sqrt(b))**2+eps
    err=2*np.sqrt(b[:,None]*np.maximum(var,0.))+b[:,None]*cap
    return np.minimum(cap,err/low[:,None])


def range_variance(y,dp,v,eps):
    """Bhatia-Davis upper bound including the epsilon-weighted zero value."""
    lo=np.minimum(0.,np.minimum.accumulate(v,axis=0))
    hi=np.maximum(0.,np.maximum.accumulate(v,axis=0))
    return np.maximum(0.,(dp+eps)[:,None]*(hi-y)*(y-lo)-eps*y*y)
