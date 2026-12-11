"""Fixed block-direction envelopes for changing shared covariance bases."""
import numpy as np
from shared_sketch import SharedMemory
from kernel import validate


class DirectionalMemory(SharedMemory):
    """Maintain blockwise absolute loss bounds; intersect scalar spectral bounds.

    The auxiliary frame is fixed before the stream, even though the covariance
    basis changes. The bounds exclude floating-point and envelope error.
    """
    def __init__(self,d,m,a,w,rank,frame,groups,eps=1e-9):
        super().__init__(d,m,a,w,rank,eps)
        frame=np.asarray(frame,dtype=complex)
        if (frame.shape!=(d,d) or not np.isfinite(frame).all()
                or not np.allclose(frame.conj().T@frame,np.eye(d),atol=1e-12,rtol=0)
                or not groups or any(not isinstance(g,int) or g<1 for g in groups)
                or sum(groups)!=d):
            raise ValueError('invalid fixed directional partition')
        self.frame=frame.copy()
        cuts=np.cumsum((0,)+tuple(groups))
        self.groups=tuple(slice(i,j) for i,j in zip(cuts[:-1],cuts[1:]))
        self.block=np.zeros((len(a),1+2*m,len(groups),len(groups)))

    def _record_directional_loss(self,frame,rotated):
        f=self.frame.conj().T@frame
        e=f[:,-1]
        b=np.einsum('di,rci->rcd',f[:,:-1],rotated[...,:-1,-1])
        c=np.maximum(rotated[...,-1,-1].real,0.)
        en=np.array([np.linalg.norm(e[g]) for g in self.groups])
        bn=np.stack([np.linalg.norm(b[...,g],axis=-1) for g in self.groups],axis=-1)
        self.block*=self.a[:,None,None,None]
        self.block+=bn[..., :,None]*en+en[:,None]*bn[...,None,:]+c[...,None,None]*np.outer(en,en)

    def _mass_error(self,q):
        low,high=super()._mass_error(q)
        coord=self.frame.conj().T@q
        z=np.array([np.linalg.norm(coord[g]) for g in self.groups])
        bound=np.einsum('r,i,rcij,j->c',self.w,z,self.block,z)
        return np.minimum(low,bound),np.minimum(high,bound)

    @property
    def state_bytes(self):
        return super().state_bytes+self.frame.nbytes+self.block.nbytes


def directional_attention(q,k,v,a,w,rank,frame,groups,eps=1e-9):
    validate(q,k,v,np.ones(len(q)),eps)
    mem=DirectionalMemory(q.shape[1],v.shape[1],a,w,rank,frame,groups,eps)
    y=np.empty_like(v,dtype=float)
    lo=np.empty_like(y)
    hi=np.empty_like(y)
    raw=np.empty_like(y)
    for i in range(len(q)):
        y[i],lo[i],hi[i]=mem.step(q[i],k[i],v[i])
        qp=mem.basis.conj().T@q[i]
        mass=mem.w@np.maximum(0.,np.einsum('j,rcjk,k->rc',qp.conj(),mem.state,qp).real)
        raw[i]=(mass[1:1+mem.m]-mass[1+mem.m:])/(mass[0]+mem.eps)
    return y,lo,hi,raw,{'state_bytes':mem.state_bytes,'rank':rank,'groups':groups}
