"""One complex-k homogeneous Drude model, not a finite-film simulation."""
import json
from pathlib import Path
import numpy as np
from temporal_ramp import fraction, drude_parameters, drude_permittivity


def matrix(k,epsinf,p,g):
    return np.array([[0,-1j*k/epsinf,-1/epsinf],[-1j*k,0,0],[p,0,-g]],complex)


def mode_basis(k,epsinf,p,g):
    roots,u=np.linalg.eig(matrix(k,epsinf,p,g))
    # Forward exp(-i omega t), backward exp(+i omega t), relaxation.
    order=np.argsort(roots.imag)
    order=order[[0,2,1]]
    roots,u=roots[order],u[:,order]
    if min(abs(u[0]))<1e-12 or not (roots[0].imag<-.1 and roots[1].imag>.1):
        raise ValueError('unsupported eigenmode basis')
    return roots,u/u[0]


def scatter_drude(ni,nf,epsinf,rise,kind,step=.001,extent=8.,path='index'):
    """Time in incident cycles, omega normalized by incident omega.
    Current continuity assumes newly injected carriers have zero mean momentum.
    Complex k is held fixed; E coefficients extrapolated to t=0 using final
    eigenvalues. No assertion that this equals finite-slab detected power.
    """
    if rise<0 or min(step,extent)<=0:
        raise ValueError('invalid time grid')
    p0,g0=drude_parameters(ni,epsinf)
    p1,g1=drude_parameters(nf,epsinf)
    li,u=mode_basis(ni,epsinf,p0,g0)
    lf,v=mode_basis(ni,epsinf,p1,g1)
    y=u[:,0].copy()
    # Incident mode has unit E at t=0 in unmodulated extrapolation.
    end=extent*rise
    y*=np.exp(-2*np.pi*li[0]*end)
    if rise:
        count=int(np.ceil(2*end/step))
        h=2*end/count
        f=fraction(np.linspace(-extent,extent,2*count+1),kind)
        if path=='index':
            n=ni+(nf-ni)*f
            e=n*n
            a=epsinf-e.real
            if np.min(a)<=0 or np.min(e.imag)<0:
                raise ValueError('nonpassive frozen material')
            g=e.imag/a
            p=a*(1+g*g)
        elif path=='parameters':
            p=p0+(p1-p0)*f
            g=g0+(g1-g0)*f
        else:
            raise ValueError('unknown material path')
        def rhs(y,i):
            e,b,j=y
            return 2*np.pi*np.array([(-1j*ni*b-j)/epsinf,-1j*ni*e,p[i]*e-g[i]*j])
        for i in range(0,2*count,2):
            a=rhs(y,i)
            b=rhs(y+h*a/2,i+1)
            c=rhs(y+h*b/2,i+1)
            d=rhs(y+h*c,i+2)
            y+=h*(a+2*b+2*c+d)/6
    end_coeff=np.linalg.solve(v,y)
    coeff=end_coeff*np.exp(-2*np.pi*lf*end)
    return {'center_e2':(abs(coeff)**2).tolist(),
            'end_e2':(abs(end_coeff)**2).tolist(),
            'final_roots':[[float(x.real),float(x.imag)] for x in lf],
            'basis_condition':float(np.linalg.cond(v))}


def parameter_rise_factor(ni,nf,epsinf,kind):
    """10%/90% real-index crossing positions in parameter-ramp units."""
    p0,g0=drude_parameters(ni,epsinf)
    p1,g1=drude_parameters(nf,epsinf)
    def progress(f):
        n=np.sqrt(drude_permittivity(1.,epsinf,p0+(p1-p0)*f,g0+(g1-g0)*f))
        return (n.real-ni.real)/(nf.real-ni.real)
    if np.any(np.diff(progress(np.linspace(0,1,1001)))<=0):
        raise ValueError('unsupported nonmonotone parameter path')
    roots=[]
    for target in (.1,.9):
        lo,hi=-8.,8.
        for _ in range(60):
            mid=(lo+hi)/2
            if progress(fraction(mid,kind))<target:
                lo=mid
            else:
                hi=mid
        roots.append((lo+hi)/2)
    return roots


def matched_parameter_scatter(ni,nf,epsinf,rise,kind,step=.001,extent=8.):
    """Match real-index 10--90 duration and reference to its midpoint."""
    u0,u1=parameter_rise_factor(ni,nf,epsinf,kind)
    width=rise/(u1-u0)
    offset=width*(u0+u1)/2
    r=scatter_drude(ni,nf,epsinf,width,kind,step=step,extent=extent,path='parameters')
    r['parameter_rise_cycles']=width
    r['real_index_midpoint_offset_cycles']=offset
    # Incoming E coefficient at real-index midpoint: unit modulus, since
    # initial mode is at real incident frequency and fixed complex k.
    r['center_e2']=(np.asarray(r['center_e2'])*np.exp(
        4*np.pi*offset*np.array(r['final_roots'])[:,0])).tolist()
    return r


def main():
    ni,nf=1+.1j,.35+.92j
    rows=[]
    for eps in (5.,5.3,5.6):
        for kind in ('tanh','erf','linear','cosine'):
            for path in ('index','parameters'):
                a=scatter_drude(ni,nf,eps,6.75/13,kind,step=.002,path=path)
                b=scatter_drude(ni,nf,eps,6.75/13,kind,step=.001,path=path)
                c=scatter_drude(ni,nf,eps,6.75/13,kind,step=.001,extent=6.,path=path)
                rows.append({'epsinf':eps,'kind':kind,'path':path,**b,
                             'refinement_abs':abs(a['center_e2'][1]-b['center_e2'][1]),
                             'extent_abs':abs(c['center_e2'][1]-b['center_e2'][1])})
    matched=[]
    for eps in (5.,5.3,5.6):
        for kind in ('tanh','erf','linear','cosine'):
            a=matched_parameter_scatter(ni,nf,eps,6.75/13,kind,step=.002)
            b=matched_parameter_scatter(ni,nf,eps,6.75/13,kind,step=.001)
            matched.append({'epsinf':eps,'kind':kind,**b,
                            'refinement_abs':abs(a['center_e2'][1]-b['center_e2'][1])})
    abrupt={str(e):scatter_drude(ni,nf,e,0.,'erf') for e in (5.,5.3,5.6)}
    rise_rows=[{'rise_fs':t,**scatter_drude(ni,nf,5.3,t/13,'erf')}
               for t in (5.,6.,6.157201213563904,6.75,7.,8.,9.,10.)]
    out={'model':'homogeneous complex-k Drude; carrier-injection continuity',
         'incident_n':[ni.real,ni.imag],'final_n':[nf.real,nf.imag],'period_fs':13.,
         'rise_fs':6.75,'rows':rows,'matched_parameter_paths':matched,'abrupt':abrupt,'rise_sweep':rise_rows,'numpy':np.__version__}
    Path(__file__).with_name('temporal-drude-result.json').write_text(json.dumps(out,indent=2,allow_nan=False)+'\n')
    for r in rows:
        print(r['epsinf'],r['kind'],r['path'],r['center_e2'][1],r['refinement_abs'],r['extent_abs'])
    print('matched paths',[(r['epsinf'],r['kind'],r['parameter_rise_cycles']*13,r['center_e2'][1],r['refinement_abs']) for r in matched])
    print('abrupt',{k:v['center_e2'][1] for k,v in abrupt.items()})
    print('rise sweep',[(r['rise_fs'],r['center_e2'][1]) for r in rise_rows])


if __name__=='__main__':
    main()
