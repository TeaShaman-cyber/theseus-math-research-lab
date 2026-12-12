"""Finite shape-family and support-constrained scan estimators."""
import json
from fractions import Fraction
from pathlib import Path
import numpy as np
from scan_covariance import contrast, trapezoid, template_weights, variance


def pulse(t,fwhm,shift,kind):
    """Nonnegative synthetic shape normalized on the measured window."""
    t=np.asarray(t,float)
    if fwhm<=0 or not np.isfinite([fwhm,shift]).all():
        raise ValueError('invalid pulse')
    x=(t-shift)/fwhm
    if kind=='gaussian':
        y=np.exp(-4*np.log(2)*x*x)
    elif kind=='sech2':
        y=1/np.cosh(2*np.arccosh(np.sqrt(2))*x)**2
    elif kind=='lorentz':
        y=1/(1+4*x*x)
    else:
        raise ValueError('unknown shape')
    return y/(trapezoid(t)@y)


def penalized_weights(s,t,cov,shapes,lam):
    """GLS minimizing variance plus mean squared shape-response mismatch."""
    s,t,cov,shapes=map(lambda x:np.asarray(x,float),(s,t,cov,shapes))
    if lam<0 or not np.isfinite(lam) or shapes.ndim!=2 or len(shapes)==0 or shapes.shape[1]!=len(s):
        raise ValueError('invalid shape penalty')
    d=(shapes-s)/np.linalg.norm(s)
    return template_weights(s,t,cov+lam*(d.T@d)/len(d))


def select_weights(s,t,cov,shapes,tolerance):
    """Least variance feasible candidate on a fixed grid, not global QP."""
    if tolerance<0 or not np.isfinite(tolerance):
        raise ValueError('invalid tolerance')
    shapes=np.asarray(shapes,float)
    best=None
    for lam in np.r_[0,np.geomspace(.01,1e8,201)]:
        c=penalized_weights(s,t,cov,shapes,lam)
        if np.max(abs(shapes@c-1))<=tolerance:
            v=variance(c,cov)
            if best is None or v<best[0]:
                best=v,c,float(lam)
    if best is None:
        raise ValueError('no feasible grid candidate')
    return best[1],best[2]


def support_weights(w,t,cov,inside):
    """Minimum variance with exact area on supported signals and affine baseline rejection."""
    w,t,cov,inside=np.asarray(w,float),np.asarray(t,float),np.asarray(cov,float),np.asarray(inside,bool)
    outside=~inside
    if inside.shape!=w.shape or not inside.any() or outside.sum()<2:
        raise ValueError('need signal and at least two background points')
    tc=(t-t.mean())/np.max(abs(t-t.mean()))
    x=np.column_stack((np.ones_like(t),tc))
    d=x[outside]
    if np.linalg.matrix_rank(d)!=2:
        raise ValueError('background samples do not span affine nuisance')
    m=cov[np.ix_(outside,outside)]
    a=-np.linalg.solve(m,cov[np.ix_(outside,inside)]@w[inside])
    r=np.linalg.solve(m,d)
    c=w.copy()
    c[outside]=a+r@np.linalg.solve(d.T@r,-x[inside].T@w[inside]-d.T@a)
    return c


def tail_bound(c,w,inside,mass):
    """For nonnegative normalized shapes, relative area bias bound."""
    c,w,inside=np.asarray(c,float),np.asarray(w,float),np.asarray(inside,bool)
    if not 0<=mass<=1 or np.any(w<=0) or not np.array_equal(c[inside],w[inside]):
        raise ValueError('invalid support or tail premise')
    return float(mass*np.max(abs(c[~inside]/w[~inside]-1),initial=0))


def witness_columns(s,t):
    t=np.asarray(t,float)
    return np.column_stack([s,np.ones_like(t),t/np.max(abs(t))])


def signed_witness(s,t,cov,shapes,lam):
    """Candidate dual coefficients; their validity does not require optimality."""
    s,t,cov,shapes=map(lambda x:np.asarray(x,float),(s,t,cov,shapes))
    c=penalized_weights(s,t,cov,shapes,lam)
    d=shapes-s
    a=-lam*(d@c)/(len(shapes)*(s@s))
    mu=np.linalg.lstsq(witness_columns(s,t),cov@c-d.T@a,rcond=None)[0]
    return mu,a


def witness_sd_lower(s,t,cov,shapes,mu,a,tol):
    """Cauchy-Schwarz lower bound for every feasible linear estimator."""
    d=np.asarray(shapes)-np.asarray(s)
    z=witness_columns(s,t)@mu+d.T@a
    denom=float(z@np.linalg.solve(cov,z))
    if denom<=0:
        return 0.
    return float(max(0.,mu[0]-tol*np.sum(abs(a)))/np.sqrt(denom))


def ar1_inverse_quadratic(z,rho):
    """Exact quadratic form for unit-variance AR(1) precision matrix."""
    if len(z)<2 or abs(rho)>=1:
        raise ValueError('invalid AR(1) model')
    return (z[0]**2+z[-1]**2+(1+rho**2)*sum(x*x for x in z[1:-1])
            -2*rho*sum(x*y for x,y in zip(z,z[1:])))/(1-rho**2)


def exact_ar1_ratio_squared(s,t,shapes,mu,a,tol,rho,baseline):
    """Exact rational certificate on the frozen binary64 shape samples.

    rho and tolerance are exact caller-supplied rationals. Coefficients and
    sampled shapes are interpreted as exact rationals, not interval data.
    """
    s,t,mu,a,baseline=([Fraction(x) for x in v] for v in (s,t,mu,a,baseline))
    tscale=max(abs(x) for x in t)
    p=[[Fraction(x) for x in row] for row in shapes]
    tol,rho=Fraction(tol),Fraction(rho)
    z=[mu[0]*si+mu[1]+mu[2]*ti/tscale
       +sum(aj*(row[i]-si) for aj,row in zip(a,p))
       for i,(si,ti) in enumerate(zip(s,t))]
    low=max(Fraction(0),mu[0]-tol*sum(abs(x) for x in a))
    q=ar1_inverse_quadratic(z,rho)
    v=sum(bi*bj*rho**abs(i-j) for i,bi in enumerate(baseline)
          for j,bj in enumerate(baseline))
    return low*low/(q*v) if q>0 and v>0 else Fraction(0)


def best_lower_witness(s,t,cov,shapes,tol,baseline):
    best=(-1.,None,None,None)
    scale=np.sqrt(variance(baseline,cov))
    for lam in np.r_[0,np.geomspace(.01,1e8,201)]:
        mu,a=signed_witness(s,t,cov,shapes,lam)
        lower=witness_sd_lower(s,t,cov,shapes,mu,a,tol)/scale
        if lower>best[0]:
            best=lower,float(lam),mu,a
    lower,lam,mu,a=best
    ratio2=exact_ar1_ratio_squared(s,t,shapes,mu,a,Fraction(str(tol)),Fraction(3,10),baseline)
    # Choose a conservative two-decimal threshold and verify in rationals.
    hundredths=int(np.floor(100*lower))
    while hundredths>0 and ratio2<Fraction(hundredths,100)**2:
        hundredths-=1
    return {'numerical_sd_ratio_lower':lower,'lambda':lam,'mu':mu.tolist(),'a':a.tolist(),
            'exact_squared_ratio':str(ratio2),'certified_sd_ratio_lower':hundredths/100,
            'exact_threshold_verified':ratio2>=Fraction(hundredths,100)**2}


def main():
    t=np.linspace(-1000/3,1000/3,21)
    w=trapezoid(t)
    s=pulse(t,150,0,'gaussian')
    b=contrast(w,10)
    bc=b/(b@s)
    kinds=('gaussian','sech2','lorentz')
    train={k:np.array([pulse(t,f,x,k) for f in (120,135,150,165,180)
                       for x in (-20,-10,0,10,20)]) for k in kinds}
    dense={k:np.array([pulse(t,f,x,k) for f in np.linspace(120,180,61)
                       for x in np.linspace(-20,20,41)]) for k in kinds}
    covs={str(r):r**np.abs(np.subtract.outer(np.arange(21),np.arange(21))) for r in (0.,.3,.7)}
    design=covs['0.3']
    filters={'integral':bc,'integral_uncalibrated':b,'nominal':template_weights(s,t,design)}
    selection={}
    lower_bounds={}
    for name,p in [('g',train['gaussian']),('gs',np.vstack([train[k] for k in kinds[:2]])),
                   ('gsl',np.vstack([train[k] for k in kinds]))]:
        for tol in (.03,.01):
            key=f'{name}_{tol}'
            lower_bounds[key]=best_lower_witness(s,t,design,p,tol,bc)
            try:
                c,lam=select_weights(s,t,design,p,tol)
            except ValueError:
                selection[key]={'status':'no_grid_candidate'}
                continue
            filters[key]=c
            selection[key]={'lambda':lam,'train_max_bias':float(np.max(abs(p@c-1)))}
    support={}
    for k in (3,4,5,6,7,8):
        mask=np.abs(np.arange(21)-10)<=k
        c=support_weights(w,t,design,mask)
        key=f'support_{k}'
        filters[key]=c
        support[key]={'radius_fs':float(t[10+k]),'tail_multiplier':tail_bound(c,w,mask,1.),
                      'max_tail_mass':{name:float(np.max(p[:,~mask]@w[~mask])) for name,p in dense.items()}}
    result={}
    for name,c in filters.items():
        bias={k:float(np.max(abs(p@c-1))) for k,p in dense.items()}
        ratio={r:float(np.sqrt(variance(c,v)/variance(bc,v))) for r,v in covs.items()}
        # Scale illustration only: baseline SNR held at 5.6 in each scenario.
        rmse={r:{k:float(np.hypot(sd/5.6,e)) for k,e in bias.items()} for r,sd in ratio.items()}
        result[name]={'weights':c.tolist(),'max_abs_bias':bias,'sd_ratio':ratio,'relative_rmse':rmse}
    out={'design_rho':.3,'test_rho':[0.,.3,.7],'n':21,'window_fs':t.tolist(),
         'training_widths_fs':[120,135,150,165,180],'training_shifts_fs':[-20,-10,0,10,20],
         'dense_widths_fs':[120,180,61],'dense_shifts_fs':[-20,20,41],
         'nominal_fwhm_fs':150,'shape_families':list(kinds),'selection':selection,'support':support,
         'illustrative_baseline_snr':5.6,'results':result,'lower_bounds':lower_bounds,
         'nominal_shape':s.tolist(),'training_shapes':{k:v.tolist() for k,v in train.items()},
         'numpy':np.__version__}
    Path(__file__).with_name('robust-scan-result.json').write_text(json.dumps(out,indent=2,allow_nan=False)+'\n')
    print(json.dumps(selection,indent=2))
    for name,r in result.items():
        print(name,'sd ratios',r['sd_ratio'],'bias',r['max_abs_bias'],'rmse@rho.3',r['relative_rmse']['0.3'])
    print('lower bounds', {k:{'numeric':v['numerical_sd_ratio_lower'],
          'rational_threshold':v['certified_sd_ratio_lower'],'verified':v['exact_threshold_verified']}
          for k,v in lower_bounds.items()})
    print('support',json.dumps(support))


if __name__=='__main__':
    main()
