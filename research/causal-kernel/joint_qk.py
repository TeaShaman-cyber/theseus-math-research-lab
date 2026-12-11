"""Real Q/K maps calibrated on amplitudes, not on independent energies."""
import numpy as np


def maps(q,k,r,method):
    d=q.shape[1]
    if q.ndim!=2 or k.ndim!=2 or k.shape[1]!=d or not 1<=r<=d:
        raise ValueError('incompatible calibration shapes/rank')
    if not np.isfinite(q).all() or not np.isfinite(k).all():
        raise ValueError('nonfinite calibration')
    if method=='interaction':
        # Thin SVD avoids constructing the large calibration interaction matrix.
        _,s,vh=np.linalg.svd(q,full_matrices=False)
        _,t,wh=np.linalg.svd(k,full_matrices=False)
        si=np.divide(1.,s,out=np.zeros_like(s),where=s>s.max()*1e-12)
        ti=np.divide(1.,t,out=np.zeros_like(t),where=t>t.max()*1e-12)
        u,z,vt=np.linalg.svd((s[:,None]*(vh@wh.T))*t,full_matrices=False)
        n=min(r,len(z))
        a=np.zeros((d,r))
        b=np.zeros_like(a)
        a[:,:n]=(vh.T*si)@u[:,:n]*np.sqrt(z[:n])
        b[:,:n]=(wh.T*ti)@vt[:n].T*np.sqrt(z[:n])
        return a,b
    if method=='keys':
        x=k
    elif method=='joint':
        x=np.concatenate((q/max(np.linalg.norm(q),1e-300),k/max(np.linalg.norm(k),1e-300)))
    else:
        raise ValueError('unknown calibration method')
    u=np.linalg.svd(x,full_matrices=True)[2][:r].T
    return u,u.copy()


def residual_factors(a,b):
    u,s,vt=np.linalg.svd(np.eye(a.shape[0])-a@b.T,full_matrices=False)
    return u*np.sqrt(s),vt.T*np.sqrt(s)


def residual_budget(q,k,c,d,a,w):
    energy=np.sum((k@d)**2,axis=1)
    qe=np.sum((q@c)**2,axis=1)
    acc=np.zeros(len(a))
    result=np.empty(len(q))
    for i,e in enumerate(energy):
        acc=a*acc+e
        result[i]=qe[i]*(w@acc)
    return result


def output_bound(y,dp,b,v,eps):
    delta=2*np.sqrt(dp)*np.sqrt(b)+b
    dlo=np.maximum(0.,np.sqrt(dp)-np.sqrt(b))**2
    cap=np.maximum.accumulate(abs(v),axis=0)+abs(y)
    return cap*np.minimum(1.,delta/(dlo+eps))[:,None]


def grouped_budget(q,k,c,d,a,w,block_size):
    """Weighted Minkowski and within-block Cauchy-Schwarz, exact arithmetic."""
    if not isinstance(block_size,int) or block_size<1:
        raise ValueError('invalid residual block size')
    x,y=q@c,k@d
    starts=np.arange(0,c.shape[1],block_size)
    qe=np.add.reduceat(x*x,starts,axis=1)
    ke=np.add.reduceat(y*y,starts,axis=1)
    acc=np.zeros((len(a),len(starts)))
    result=np.empty(len(q))
    for i,e in enumerate(ke):
        acc=a[:,None]*acc+e
        result[i]=np.sum(np.sqrt(qe[i]*(w@acc)))**2
    return result
