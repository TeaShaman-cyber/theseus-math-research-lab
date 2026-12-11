"""Conditional exact-arithmetic enclosure given external factor-error budgets."""
import numpy as np


def output_interval(f,q,w,eta,eps):
    """Assume aligned true factors differ in spectral norm by at most eta.

    Frobenius budgets are sufficient. This float64 implementation is a
    numerical witness, not outward-rounded interval arithmetic; it does not
    estimate the actual QR recurrence error or errors in q, w, eps.
    """
    if (f.ndim!=4 or f.shape[-1]!=f.shape[-2] or f.shape[1]<3
            or f.shape[1]%2!=1 or q.shape!=(f.shape[-1],)
            or w.shape!=(f.shape[0],) or eta.shape!=f.shape[:2]
            or np.any(w<0) or np.any(eta<0) or not np.isfinite(eps) or eps<=0
            or not all(np.isfinite(x).all() for x in (f,q,w,eta))):
        raise ValueError('invalid factor interval inputs')
    r=np.linalg.norm(f@q,axis=-1)
    b=eta*np.linalg.norm(q)
    lower=w@np.maximum(r-b,0.)**2
    upper=w@(r+b)**2
    m=(f.shape[1]-1)//2
    nl=lower[1:1+m]-upper[1+m:]
    nu=upper[1:1+m]-lower[1+m:]
    dl=lower[0]+eps
    du=upper[0]+eps
    return np.minimum(nl/dl,nl/du),np.maximum(nu/dl,nu/du)
