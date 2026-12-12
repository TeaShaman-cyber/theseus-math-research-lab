"""One-mode real-linear surrogate, not a Maxwell solver or device calibration."""
import numpy as np


def matrix(alpha,beta):
    p,q=alpha+beta,1j*(alpha-beta)
    return np.array([[p.real,q.real],[p.imag,q.imag]])


def intensity_design(phi):
    """I(phi)=c0+c1*cos(2phi)+c2*sin(2phi)."""
    phi=np.asarray(phi)
    return np.column_stack((np.ones_like(phi),np.cos(2*phi),np.sin(2*phi)))


def coherent_recover(z,y):
    z,y=np.asarray(z,complex),np.asarray(y,complex)
    x=np.column_stack((z,z.conj()))
    if np.linalg.matrix_rank(x)!=2:
        raise ValueError('input probes must span two real quadratures')
    return np.linalg.lstsq(x,y,rcond=None)[0]


def fit_decay(x,y,kind):
    """Descriptive fit with unknown background and nonnegative amplitude."""
    x,y=np.asarray(x,float),np.asarray(y,float)
    if np.any(x<=0) or not np.isfinite(x).all() or not np.isfinite(y).all():
        raise ValueError('invalid observations')
    t=x/8
    transforms={'exponential':t-1,'gaussian':t*t-1,'power':np.log(t)}
    u=transforms[kind]
    rates=np.geomspace(.01,40,4000)
    f=np.exp(-rates[:,None]*u)
    fc=f-f.mean(axis=1,keepdims=True)
    yc=y-y.mean()
    den=np.sum(fc*fc,axis=1)
    amp=np.maximum(0,np.divide(fc@yc,den,out=np.zeros_like(den),where=den>0))
    bg=y.mean()-amp*f.mean(axis=1)
    sse=np.sum((amp[:,None]*f+bg[:,None]-y)**2,axis=1)
    i=np.argmin(sse)
    return {'rate':float(rates[i]),'amplitude':float(amp[i]),
            'background':float(bg[i]),'sse':float(sse[i])}


def main():
    import json
    from pathlib import Path
    # Manually read center coordinates from rendered arXiv v1 PDF p.11.
    # Pixel estimates only; no original data or experimental error bars.
    pixels=np.array([[265,398],[281,455],[293,469],[311,490],[366,502],[497,494]],float)
    def calibrate(p):
        return (p[:,0]-201)/8,(496-p[:,1])/25
    x,y=calibrate(pixels)
    kinds=('exponential','gaussian','power')
    fits={k:fit_decay(x,y,k) for k in kinds}
    rng=np.random.default_rng(270)
    wins={k:0 for k in kinds}
    for _ in range(250):
        xx,yy=calibrate(pixels+rng.uniform(-2,2,size=pixels.shape))
        rr={k:fit_decay(xx,yy,k)['sse'] for k in kinds}
        wins[min(rr,key=rr.get)]+=1
    designs={}
    for name,phi in [('one',[0]),('two',[0,np.pi/2]),('three',[0,np.pi/3,2*np.pi/3]),('four',np.arange(4)*np.pi/4)]:
        m=intensity_design(phi)
        s=np.linalg.svd(m,compute_uv=False)
        rank=int(np.linalg.matrix_rank(m))
        designs[name]={'rank':rank,'singular_values':s.tolist(),
                       'condition':float(s[0]/s[-1]) if rank==3 else None}
    coherent={}
    for degrees in (1,5,15,30,60,90):
        z=np.exp(1j*np.deg2rad([0,degrees]))
        coherent[str(degrees)]=float(np.linalg.cond(np.column_stack((z,z.conj()))))
    result={'figure':'arXiv:2605.15632v1 PDF page 11 Fig.4; manual reading',
            'pixels':pixels.tolist(),'pixel_calibration':{'x0':201,'px_per_fs':8,'y0':496,'px_per_au':25},
            'x_fs':x.tolist(),'y_au':y.tolist(),'fits':fits,'digitization_jitter_wins':wins,
            'jitter_trials':250,'seed':270,'jitter_pixel_bound':2,
            'intensity_designs':designs,'coherent_design_condition':coherent,
            'cascade_example':{'alpha':.8,'beta':.2,'single_singular_values':[1,.6],
                'aligned_two_step_gain':float(np.linalg.norm(matrix(.8,.2)@matrix(.8,.2),2)),
                'rotated_two_step_gain':float(np.linalg.norm(matrix(.8j,.2j)@matrix(.8j,.2j),2))},
            'numpy':np.__version__}
    Path(__file__).with_name('result.json').write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')
    print(json.dumps(result,indent=2,allow_nan=False))


if __name__=='__main__':
    main()
