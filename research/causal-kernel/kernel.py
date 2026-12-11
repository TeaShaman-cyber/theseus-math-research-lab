"""Independent causal squared-complex-inner-product kernel with stationary envelope."""
import numpy as np


def features(x):
    """Real Hilbert-Schmidt isometry of rank-one Hermitian matrices."""
    i,j=np.triu_indices(x.shape[1],1)
    z=x[:,i]*x[:,j].conj()
    return np.concatenate((np.abs(x)**2,np.sqrt(2)*z.real,np.sqrt(2)*z.imag),axis=1)


def validate(q,k,v,g,eps):
    if (q.ndim!=2 or q.shape!=k.shape or v.ndim!=2 or len(v)!=len(q)
            or g.shape!=(len(q),) or not len(q) or not q.shape[1]
            or np.iscomplexobj(v) or np.iscomplexobj(g) or not np.isfinite(eps) or eps<=0
            or np.any(g<0) or not all(np.isfinite(a).all() for a in (q,k,v,g))):
        raise ValueError('invalid kernel inputs')


def direct_rows(q,k,v,g,eps,rows):
    end=int(rows[-1])+1
    lag=rows[:,None]-np.arange(end)[None,:]
    w=np.abs(q[rows]@k[:end].conj().T)**2
    w*=np.where(lag>=0,g[np.maximum(lag,0)],0.)
    return (w@v[:end])/(w.sum(axis=1)[:,None]+eps)


def direct(q,k,v,g,eps=1e-9,tile=128):
    validate(q,k,v,g,eps)
    return np.concatenate([direct_rows(q,k,v,g,eps,np.arange(i,min(i+tile,len(q))))
                           for i in range(0,len(q),tile)],axis=0)


def fft_attention(q,k,v,g,eps=1e-9,block=16):
    validate(q,k,v,g,eps)
    if block<=0:
        raise ValueError('positive block required')
    n=len(q)
    nfft=1<<(2*n-2).bit_length()
    a,b=features(q),features(k)
    values=np.column_stack((np.ones(n),v))
    spectrum=np.fft.rfft(g,n=nfft)
    acc=np.zeros((n,values.shape[1]))
    for i in range(0,a.shape[1],block):
        j=min(i+block,a.shape[1])
        x=b[:,i:j,None]*values[:,None,:]
        f=np.fft.rfft(x,n=nfft,axis=0)
        f*=spectrum[:,None,None]
        h=np.fft.irfft(f,n=nfft,axis=0)[:n]
        acc+=np.einsum('ti,tiv->tv',a[:,i:j],h)
    # Heuristic scale-sensitive guard, not a certified FFT error bound.
    scale=np.sum(np.abs(q)**2,axis=1)*np.sum(np.abs(k)**2)*np.max(g)
    floor=128*np.finfo(float).eps*scale
    bad=(acc[:,0]<=floor)|~np.isfinite(acc).all(axis=1)
    out=np.empty_like(acc[:,1:])
    out[~bad]=acc[~bad,1:]/(acc[~bad,0,None]+eps)
    rows=np.flatnonzero(bad)
    for i in range(0,len(rows),128):
        sel=rows[i:i+128]
        out[sel]=direct_rows(q,k,v,g,eps,sel)
    return out,{'fallback_rows':int(bad.sum()),'nfft':nfft,'features':a.shape[1],
                'feature_bytes':a.nbytes+b.nbytes,
                'fft_block_explicit_bytes':(n*8+(nfft//2+1)*16+nfft*8)*min(block,a.shape[1])*values.shape[1]}
