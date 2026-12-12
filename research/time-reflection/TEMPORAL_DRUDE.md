# Temporal Maxwell/Drude ramp sensitivity (#270)

Continuation of the identifiability and scan uncertainty investigations. User
authorized contacting Ohad Segal; first data request sent on 2026-12-12.
No new correspondence in this iteration. No raw FROG or delay-scan arrays
received/used. All new numerical results are homogeneous-mode controls,
not a finite-film reconstruction or prediction of detected reflection.

## Source and model boundaries

Primary: Segal et al., Science DOI 10.1126/science.aek6411, supplement
SHA256 ab7d7c15e86eaf2d7259ed420d2a2d21dd4952abedff3990ce3ecb4fa1c79da8.
Visually reread S1 pp3–4, S4 pp24–30 (PDF page numbers including cover).
S1 Eq S1 estimates the real index change magnitude proportional to the
normalized integral of squared modulator intensity (two-photon absorption).
FROG 8 fs FWHM gives 6.75 fs 10–90 rise, inferred complex endpoint
change -.65+.82i. Eq S1 does not specify the full time-dependent
imaginary part or microscopic Drude coefficients. S4 uses smooth
monotone lossless ramp; its exact analytical shape not specified in
these pages. S4 p30 estimates abrupt lossless order-unity, smooth
lossless ~1e-4, abrupt dispersive ~1e-3, smooth dispersive ~1e-6 and
finite geometry/absorption ~1e-7 power relative to incident probe.
Authors explicitly state order-of-magnitude heuristic uncertainty.
We do NOT equate those power estimates to our electric modal amplitudes.

Prior-art route: Electrodynamics of photonic temporal interfaces,
https://doi.org/10.1038/s41377-025-01947-2 (complex dispersion and
dependence of temporal matching on microscopic mechanism; relevant
abstract/source excerpts inspected). Ordinary CdO Drude permittivity
and example epsilon_inf=5.3 from a different sample/model:
https://doi.org/10.1515/nanoph-2023-0215 (Methods 4.1).
Published range 5–5.6 for In:CdO discussed in
https://d-nb.info/126417098X/34 (source excerpt). These motivate synthetic
epsilon_inf controls, not measured parameters for Segal's sample.
Companion Segal et al. https://doi.org/10.1103/zvs7-9vgn discusses
subcycle time refraction and interband pumping. Main preprint
arXiv:2605.15632 reread via AlphaXiv; reference numbering differs from
publisher supplement (preprint ref38 is a synthetic lattice paper).
Exact final-paper ref38 Drude implementation was not independently
recovered in this pass. No claim to reproduce it. Solvable oscillator
control from smooth tanh frequency-squared quench literature:
https://doi.org/10.1140/epjc/s10052-019-6581-2 (Bogoliubov coefficients).
Standard equations and numerical techniques, no novelty claim.

## Lossless control

Plane Fourier mode, fixed real k, mu=1, instantaneous lossless D=n(t)^2 E
in normalized units. Maxwell gives D''+omega(t)^2 D=0 with time measured
in incident cycles and omega(t)=2pi n_i/n(t). Initialize
D=n_i^2,D'=-i*2pi*n_i^2 (unit E); exact free propagation on each midpoint
frozen-frequency slice gives real 2x2 determinant-one transfer.
Project outgoing D_+=(D+iD'/omega_f)/2 and D_-=(D-iD'/omega_f)/2.
Electric coefficient squared |D_-/n_f^2|^2, not energy conservation.
Wronskian invariant (|D_+|^2-|D_-|^2)*omega_f/(omega_i*n_i^4)=1.
For abrupt jump n_i=1,n_f=.35 it gives 7.03873386, agrees with S9
electric coefficient formula. Pump modulation may supply energy; this
is not a passive reflectance.

Use n(t)=n_i+(n_f-n_i)F(t/rise), F monotone with F(-.5)=.1,F(.5)=.9.
Four independently chosen profiles: tanh, integral Gaussian (erf),
clipped linear (corners), clipped sinusoidal transition (continuous
first derivative, nonanalytic endpoints). Uniform 10–90 rise 6.75/13
cycles, ±8 rise widths, step .00025 cycles with .0005 refinement.
At that rise squared electric coefficients: erf .0009850917,
tanh .0032194930, cosine .0090191822, linear .0115713763.
Ratio max/min ~11.75. Even the smooth analytic choices differ by
factor3.27. At 1,1.5,2 cycles analytic profiles very small, piecewise
ramps retain oscillatory algebraic tails. Thus exponential decline is
a property of a smooth profile/model family, not a theorem following
from rise time alone. Not an alternative mechanism or challenge to the
observed effect. No exact reconstruction of authors' S16 curve.
For 1–2 cycle very small values, numerical floor/truncation matters;
do not infer exact vanishing. Across all lossless cases max Wronskian
drift5.16e-12; at 6.75fs max step-refinement difference3.81e-7
absolute, mostly nonsmooth linear ramp. Independent closed-form
omega^2 tanh quench control: beta^2 =
sinh^2(pi*tau*(wf-wi)/2)/(sinh(pi*tau*wi)*sinh(pi*tau*wf)),
tau=rise/(2 atanh(.8)); convert to electric coefficient squared by
(ni/nf)^4*wi/wf. This control uses rise in omega^2, not n, verified
at .1,.5,1 cycles. Also no-modulation and abrupt controls.

Gaussian 8fs intensity I(t)=exp(-4ln2*(t/8)^2) yields I^2 TPA
10–90 cumulative width6.1572012fs, not measured6.75fs. Thus replacing
actual FROG by its FWHM is consequential.

## Drude endpoint identifiability

For omega normalized by incident omega_0, frozen material
epsilon(omega)=epsilon_inf-p/(omega^2+i*g*omega),
p=omega_p^2/omega_0^2, g=gamma/omega_0.
At omega=1 let e=n^2, a=epsilon_inf-Re(e).
For any epsilon_inf>Re(e), choose g=Im(e)/a, p=a(1+g^2).
Thus one complex n at one frequency admits a continuum of Drude
parameter pairs, even under passivity, and two endpoints leave
epsilon_inf and the trajectory between endpoints unspecified.
If demand fixed epsilon_inf and equal g at both endpoints
n0=1+.1i and n1=.35+.92i, the unique fitted epsilon_inf=1.7620270,
g=.25905829. The separate-literature In:CdO range5–5.6 cannot satisfy
this additional constant-damping constraint for these rounded n
values. This is a conditional incompatibility, not an experimental
contradiction or proof that epsilon_inf is measured in this sample.
At illustrative epsilon_inf5.3:
p0=4.31928074,p1=6.09274842,g0=.04640371,g1=.10690749;
gamma0=2.24279e13 and gamma1=5.16707e13 rad/s (T0=13fs).
Need independent broadband dispersion or microscopic calibration.

## Homogeneous dispersive dynamic control

Normalize k by omega0/c; fix k=n0 complex, as in S4's complex-k
discussion. In a spatial Fourier-mode convention exp(i k z), time
variable t in incident cycles, state y=(E,H,J) with scaled H,J:
 y'=2pi A y,
 A=[[0,-i k/epsilon_inf,-1/epsilon_inf],[-i k,0,0],[p,0,-g]].
This is Maxwell plus J'=omega_p^2 E-gamma J under zero mean momentum
carrier injection and fixed epsilon_inf; other microscopic mechanisms
may require different equations/jump conditions. Abrupt control
matches continuous E,H,J. For static endpoints choose eigenvectors
normalized to E=1. Initial forward mode eigenvalue -i in units of
omega0. Final forward/backward roots have negative/positive imaginary
parts, plus a slow relaxation mode. RK4 across finite ramp ±8 widths,
then project on final eigenbasis. Extrapolate outgoing modal amplitudes
back to ramp midpoint using final free evolution (also store values
at end). This is an explicit amplitude convention in a complex-k
homogeneous mode, not a power/flux normalization, not finite-slab
boundary conditions, not full causal pulse propagation. Cannot infer
measured efficiency from it. Eigenbasis conditioning archived.

Two paths with same endpoints: (A) interpolate complex n along line
via F, invert frozen Drude at each time; (B) interpolate p and g
linearly in F, derive actual frozen n. (B) has a different real-index
10–90 rise at a given parameter-ramp width. First test same parameter
width (recorded separately), then solve by bisection for real-index
10/90 crossings and rescale parameter-ramp duration so actual real n
rise exactly6.75fs. Reference extrapolated modes to midpoint of
these crossings. For epsilon_inf5.3 this needs parameter width
9.229–9.336fs depending profile. Monotonicity screen sampled on1001
points; not interval proof. Source does not validate either path.
At epsilon_inf5.3, comparable real-index rise:
shape | interpolate n | interpolate p,g with matched real n rise
tanh | 7.40763e-5 | 9.75245e-7
erf | 2.88622e-5 | 5.95170e-8
linear | 1.84525e-4 | 1.12320e-5
cosine | 2.87435e-5 | 1.27341e-6
The erf case differs by ~485x, despite same endpoints and rise.
This shows missing time-path information can dominate the modeled
response. It is not a bound for physical CdO: path choices are
synthetic, imaginary-index histories differ, full physical admissibility
not established. Even inferred n(t) at a single frequency need not
uniquely specify a time-varying constitutive law.

Abrupt epsilon_inf5.0/5.3/5.6: backward electric coefficients squared
.00498039/.00453423/.00414564. With n-path smooth erf at5.3, time
rise6.1572fs gives6.69049e-5 vs6.75fs2.88622e-5, ~2.32x.
5–10fs sweep: .000304934 to2.59334e-7. Local numerical d log(E^2)/dt
near6.75fs ~-1.44047 per fs (central finite difference ±.1fs).
This quantifies sensitivity in this model, not experiment. Across
24 original rows maximum relative dt .002→.001 refinement2.45e-5
and extent6→8 difference1.33e-5. For matched paths dt refinement
also archived; no rigorous global ODE error certificate. No-modulation
backward8.93e-30 and forward .999999999993; abrupt matching and
crossing checks pass. No SciPy or other new dependency.

## Reproduction and disposition

Run temporal_ramp.py and temporal_drude.py with NumPy2.4.0, single BLAS
thread; focused unittest discovery. JSON files archive all rows,
parameters, eigenvalues, convergence differences and controls.
Repo Search norm_inner_le_norm FOUND via gce-reserve, request
40915e234bd84dba8e0df791d0483c10, source mathlib-analysis
Mathlib/Analysis/InnerProductSpace/Basic.lean453–458 at
d13f23b723b8a846827a245b89c10fc7d3f11612. Prior source evidence
reused; no new Lean proof or infrastructure changes.
Next physical bridge: audit exact dispersive implementation/reference
of the published S4 estimate, fit broadband calibrated frozen
dispersion and constrain actual pump-driven carrier/damping histories
using FROG and material response. Then propagate a pulse through
finite 3um slab and compare detector-normalized observables, rather
than matching arbitrary modal amplitude to reported power. Preserve
alternative paths and negative controls. First data request already
sent, no further outreach in this iteration.
