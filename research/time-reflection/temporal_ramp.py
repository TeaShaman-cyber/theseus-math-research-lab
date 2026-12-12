"""Lossless temporal Maxwell mode and Drude endpoint identifiability."""
from math import erf, atanh, asin, pi
import json
from pathlib import Path
import numpy as np


def fraction(u,kind):
    """Monotone step with 10--90 percent width one in its own variable."""
    u=np.asarray(u,float)
    if kind in ('tanh','omega2_tanh'):
        return (1+np.tanh(2*atanh(.8)*u))/2
    if kind=='erf':
        return (1+np.vectorize(erf,otypes=[float])(1.812387604873646*u))/2
    if kind=='linear':
        return np.clip(.5+.8*u,0,1)
    if kind=='cosine':
        return (1+np.sin(np.clip(2*asin(.8)*u,-pi/2,pi/2)))/2
    raise ValueError('unknown ramp')


def scatter(ni,nf,rise,kind,step=.001,extent=8.):
    """Midpoint transfer of D,D' in time measured in incident cycles.

    The omega2_tanh control defines the rise in omega squared, not n.
    Return electric-field squared coefficient, not outgoing energy flux.
    """
    if min(ni,nf,step,extent)<=0 or rise<0:
        raise ValueError('invalid parameters')
    wi,wf=2*pi,2*pi*ni/nf
    d,v=complex(ni**2),-1j*wi*ni**2
    if rise:
        count=int(np.ceil(2*extent*rise/step))
        h=2*extent*rise/count
        u=-extent+(np.arange(count)+.5)*h/rise
        f=fraction(u,kind)
        omega=(np.sqrt(wi**2+(wf**2-wi**2)*f) if kind=='omega2_tanh'
               else wi*ni/(ni+(nf-ni)*f))
        cs=np.cos(omega*h)
        sn=np.sin(omega*h)
        for c,b,a in zip(cs,sn/omega,-sn*omega):
            d,v=c*d+b*v,a*d+c*v
    forward=(d+1j*v/wf)/2
    backward=(d-1j*v/wf)/2
    return {'reflected_e2':float(abs(backward/nf**2)**2),
            'forward_e2':float(abs(forward/nf**2)**2),
            'wronskian':float((abs(forward)**2-abs(backward)**2)*wf/(wi*ni**4))}


def exact_tanh_omega(ni,nf,rise):
    wi,wf=2*pi,2*pi*ni/nf
    tau=rise/(2*atanh(.8))
    # Stable log-sinh for positive arguments.
    def ls(x):
        return x+np.log(-np.expm1(-2*x))-np.log(2)
    if wi==wf:
        return 0.
    beta2=np.exp(2*ls(pi*tau*abs(wf-wi)/2)-ls(pi*tau*wi)-ls(pi*tau*wf))
    return float((ni/nf)**4*(wi/wf)*beta2)


def drude_parameters(n,epsinf):
    """Dimensionless p=omega_p^2/omega_0^2, g=gamma/omega_0."""
    e=n*n
    a=epsinf-e.real
    if a<=0 or e.imag<0:
        raise ValueError('not passive Drude endpoint for chosen epsinf')
    g=e.imag/a
    return a*(1+g*g),g


def drude_permittivity(omega,epsinf,p,g):
    return epsinf-p/(omega*omega+1j*g*omega)


def main():
    kinds=('tanh','erf','linear','cosine')
    rises=[0.,.05,.1,.25,6.75/13,.75,1.,1.5,2.]
    rows={}
    for kind in kinds:
        rows[kind]=[]
        for rise in rises:
            a=scatter(1.,.35,rise,kind,step=.0005)
            b=scatter(1.,.35,rise,kind,step=.00025)
            rows[kind].append({'rise_cycles':rise,**b,
                'step_refinement_abs_e2':abs(a['reflected_e2']-b['reflected_e2'])})
    endpoints={}
    for epsinf in (1.8,5.,5.3,5.6,6.):
        p0,g0=drude_parameters(1+.1j,epsinf)
        p1,g1=drude_parameters(.35+.92j,epsinf)
        endpoints[str(epsinf)]={'p0':p0,'p1':p1,'g0':g0,'g1':g1,
                               'gamma0_rad_s':g0*2*pi/13e-15,'gamma1_rad_s':g1*2*pi/13e-15}
    e0=(1+.1j)**2;e1=(.35+.92j)**2
    g=(e1.imag-e0.imag)/(e0.real-e1.real)
    epsinf=e0.real+e0.imag/g
    result={'incident_period_fs':13.,'initial_n':1.,'final_n':.35,'extent_rise_widths':8.,
            'ramp_results':rows,'drude_endpoint_families':endpoints,
            'constant_damping_epsinf':epsinf,'constant_damping_g':g,
            'gaussian_8fs_tpa_rise_fs':8*1.812387604873646/np.sqrt(8*np.log(2)),
            'numpy':np.__version__}
    Path(__file__).with_name('temporal-ramp-result.json').write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')
    for kind,r in rows.items():
        print(kind,[(round(a['rise_cycles'],4),a['reflected_e2']) for a in r])
    print('endpoint example',endpoints['5.3'])
    print('fixed damping',epsinf,g,'Gaussian TPA rise',result['gaussian_8fs_tpa_rise_fs'])


if __name__=='__main__':
    main()
