"""Linear scan contrasts and conditional covariance, not raw-data reanalysis."""
import json
from pathlib import Path
import numpy as np


def trapezoid(t):
    t=np.asarray(t,float)
    if t.ndim!=1 or len(t)<2 or not np.isfinite(t).all() or np.any(np.diff(t)<=0):
        raise ValueError('need increasing finite grid')
    dt=np.diff(t)/2
    return np.r_[dt[0],dt[:-1]+dt[1:],dt[-1]]


def contrast(w,m):
    w=np.asarray(w,float)
    if m==0:
        return w.copy()
    if m<0 or m%2 or m>=len(w):
        raise ValueError('need even positive edge count below grid size')
    c=w.copy()
    c[:m//2]-=w.sum()/m
    c[-m//2:]-=w.sum()/m
    return c


def variance(c,cov):
    c,cov=np.asarray(c,float),np.asarray(cov,float)
    return float(c@cov@c)


def template_weights(s,t,cov):
    """Minimum variance linear unbiased amplitude; constant and slope nuisance."""
    s,t,cov=np.asarray(s,float),np.asarray(t,float),np.asarray(cov,float)
    x=np.column_stack((s,np.ones_like(t),t))
    if np.linalg.matrix_rank(x)!=3:
        raise ValueError('signal and nuisance must be independent')
    l=np.linalg.cholesky(cov)
    z=np.linalg.solve(l,x)
    q,r=np.linalg.qr(z,mode='reduced')
    return np.linalg.solve(l.T,q@np.linalg.solve(r.T,[1.,0.,0.]))


def figure_s14():
    # Native embedded JPEG (903x551), PDF page21, SHA256 of PDF in README.
    # Manually read error-bar caps. Midpoint estimates plotted mean.
    # Axis origins and scale in native pixel coordinates.
    caps={'A':[(183,232),(184,225),(184,223),(154,196),(93,148),(50,133),
               (59,182),(167,215),(190,237),(201,227),(194,228)],
          'B':[(426,461),(430,469),(408,471),(414,486),(430,471),(429,479),
               (441,481),(424,476),(429,481),(444,472),(429,480)]}
    x=np.linspace(-1000/3,1000/3,11)
    w=trapezoid(x)
    out={}
    for name,p in caps.items():
        a=np.array(p)
        zero={'A':209,'B':451}[name]
        y=(zero-a.mean(1))*1e-8/67.2
        sd=np.diff(a,axis=1).ravel()*1e-8/(4*67.2)
        out[name]={'caps_px':p,'zero_px':zero,'mean':y.tolist(),'marginal_sd':sd.tolist(),
                   'integral_fs':float(w@y),'independent_sd_fs':float(np.linalg.norm(w*sd)),
                   'edge_mean':float(np.delete(y,5).mean()),
                   'after_ten_edge_subtraction_fs':float(contrast(w,10)@y),
                   'published_integral_sd_fs':{'A':.6e-6,'B':.55e-6}[name]}
    return out


def main():
    ratios={}
    for m1,m2 in ((0,0),(0,10),(10,10),(4,8),(10,20)):
        c1=contrast(trapezoid(np.linspace(0,1,11)),m1)
        c2=contrast(trapezoid(np.linspace(0,1,21)),m2)
        ratios[f'{m1}->{m2}']=float(np.linalg.norm(c2)/np.linalg.norm(c1))
    # Synthetic envelope; 21 samples same approximate window as plotted S14.
    t=np.linspace(-1000/3,1000/3,21)
    w=trapezoid(t)
    def pulse(fwhm,shift):
        y=np.exp(-4*np.log(2)*((t-shift)/fwhm)**2)
        return y/(w@y)
    s=pulse(150,0)
    cases={}
    for rho in (0.,.3,.7):
        cov=rho**np.abs(np.subtract.outer(np.arange(21),np.arange(21)))
        c=template_weights(s,t,cov)
        b=contrast(w,10)
        b/=b@s
        cases[str(rho)]={'sd_ratio':float(np.sqrt(variance(c,cov)/variance(b,cov))),
                         'baseline_variance':variance(b,cov),'template_variance':variance(c,cov),
                         'template_response_minmax':[float(f(c@pulse(fwhm,shift) for fwhm in (120,150,180) for shift in (-20,0,20))) for f in (min,max)],
                         'integration_response_minmax':[float(f(b@pulse(fwhm,shift) for fwhm in (120,150,180) for shift in (-20,0,20))) for f in (min,max)]}
    out={'figure':'Science supplement Fig.S14, PDF page21, approximate raster readback only',
         'x_fs':np.linspace(-1000/3,1000/3,11).tolist(),'pixels_per_1e-8':67.2,'figure_s14':figure_s14(),
         'conditional_sd_ratios_11_to_21':ratios,'synthetic_template':cases,
         'synthetic_fwhm_fs':150,'shape_test_fwhm_fs':[120,150,180],'shape_test_shift_fs':[-20,0,20],
         'numpy':np.__version__}
    Path(__file__).with_name('scan-covariance-result.json').write_text(json.dumps(out,indent=2,allow_nan=False)+'\n')
    print(json.dumps({k:v for k,v in out.items() if k!='figure_s14'},indent=2))
    for k,v in out['figure_s14'].items():
        print(k,{a:b for a,b in v.items() if a not in ('caps_px','mean','marginal_sd')})


if __name__=='__main__':
    main()
