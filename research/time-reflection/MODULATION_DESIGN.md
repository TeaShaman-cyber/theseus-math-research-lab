# Acquisition design: drift, alternating artifacts and finite memory (#270)

Motivation: previous scan estimators face an identifiability tradeoff
when the signal shape and baseline are both uncertain. Instead of imposing
stronger shape priors, investigate the acquisition order at a fixed delay.
The historical research on structured noise motivates separating its
correlation, drift and sampling rhythm; no universal noise exponent,
resonance threshold or physical mechanism is inferred from old dialogues.

Published precedents:
- Swanson & Schlamminger, Removal of zero-point drift from AB data and
  the statistical cost, https://arxiv.org/abs/1009.1894 .
- Using the Thue-Morse Sequence to Cancel Low-Frequency Fluctuations
  (2007), https://scixplorer.org/abs/2007imtc.conf...42S/abstract .
- Hall et al., Optimizing the sensitivity of high repetition rate broadband
  transient optical spectroscopy with modified shot-to-shot detection,
  https://doi.org/10.1063/5.0143355 (2023): interleaved ADC fixed-pattern
  noise is especially problematic for ordinary pump on/off modulation.
- Shot-to-shot pump-probe acquisition, https://pubmed.ncbi.nlm.nih.gov/25090512/ .
No novelty claim for drift contrasts, Thue-Morse or modulation itself.
The new application/control here combines several nuisance constraints
and quantifies their tradeoff, not a reconstruction of any published apparatus.

Science supplement S3.1 reports averaging 10000 pulses for each modulator-on
and modulator-off condition at each delay. The chronological sequence,
pulse spacing, availability of individual records, hardware switching
constraints and any thermal carryover are not established. Do not equate
the probe-pump femtosecond delay with time between successive laser shots.

## Exact finite design

At one fixed delay, take an even number N of equally spaced measurements.
s_i=+1 (A, pump on), -1 (B, pump off), u_i=(1+s_i)/2.
Model y_i = a*u_i + b0+b1*i+b2*i^2+d*(-1)^i + h*u_(i-1)+noise_i.
The desired amplitude a is constant across the block. Previous-block
state is assumed periodic for the carryover term. This is a linear,
additive illustrative model, not a measured physical prior.
Estimate a by c^T y, c=2*s/N, with balanced s.
Then c^T u=1, c^T 1=0. Cancel linear/quadratic drift by sum s_i*i^k=0
for k=1,2. Cancel alternating additive electronics offset by
sum s_i*(-1)^i=0. Carryover bias h*R(1)/N, where
R(j)=sum s_i*s_((i-j) mod N). Cancel one-step memory by R(1)=0.
No exact cancellation for arbitrary multiplicative or nonlinear
sample memory. Periodic initialization is essential to this identity;
startup transients and unequal times require separate controls.

Unit marginal noise variance with stationary AR(1) rho yields
Var = 4/N^2 [N+2 sum_(j=1..N-1) rho^j sum_(i=j..N-1) s_i*s_(i-j)].
This is finite-block Toeplitz covariance, NOT circular covariance;
correlations across successive blocks are not included. With white noise
all balanced contrasts have variance 4/N.

Exhaustive enumeration N=16: 12870 balanced patterns, 14 cancel drift
through degree2 and parity, four additionally cancel lag1. Exact
Fraction arithmetic at rho=4/5: all four have identical variance
24695726841/244140625000 = .101153697140736 (sign/reversal equivalents).
Representative ABABBABBAAAABBBA. No global optimum claimed outside
this finite equal-weight binary design class. Comparator blocked
AAAAAAAABBBBBBBB, alternating ABAB, repeated ABBA, and length16
Prouhet-Thue-Morse ABBABAABBAABABBA (sign=(-1)^popcount(i)).
PTM additionally cancels cubic drift by vanishing moments:
sum s_i*x^i = product_(j=0..3)(1-x^(2^j)); zero of order4 at x=1.
Selected pattern cancels degree2 but not cubic (third moment -240).

At rho=.8, variance:
blocked .776838214; ABAB .035276640; ABBA .054516712;
PTM .053785975; selected .101153697.
Selected SD is ~.361 times blocked, ~1.693 times ABAB,
~1.362 times ABBA. Thus rejection of several systematic errors is NOT
free; no universal best acquisition pattern. For rho=0 all .25;
at rho=-.5 the usual alternating contrast is especially noisy (.687501).
All exact ratios archived for rho=-.5,0,.3,.8,.95. No measured SNR gain.

## Negative control: longer carryover

Replace one-step memory by h*sum_(j>=1) r^(j-1)*u_(i-j), 0<=r<1.
Periodic steady-state bias divided by h equals
[sum_(j=1..N) r^(j-1) R(j)/N]/(1-r^N).
At r=0,.1,.5,.9 respectively:
ABAB -1,-.90909,-.66667,-.52632;
ABBA 0,-.09901,-.4,-.49724;
PTM -.25,-.29752,-.43969,-.49754;
selected 0,-.02550,-.17945,-.44137.
The candidate suppresses the first lag, but NOT long memory. Gain h
is an unknown parameter, not inferred from carrier relaxation or pump
pulse width. Cannot substitute this model for measured thermal or
carrier dynamics. One cannot cancel all periodic lags (R(N)=N).
The benefit depends on which systematic errors dominate. With only
lag1 nuisance and rho=.8, selected vs PTM MSE crossover under this
model occurs at |h|/sigma=sqrt((.101153697-.053785975)/(.25^2))
~.871; below that PTM's lower variance can dominate if no other biases.
This is a conditional illustration, not an instrument specification.

## Next empirical decision

Ask for/inspect acquisition order and timestamps, existing per-shot
or per-block pump-off detector output and synchronized laser-power
references. Fit drift, alternating electronics component, noise
correlation and carryover separately on independent calibration blocks;
preserve signal response in held-out data or injection controls.
If only already-averaged delay values exist, this design cannot be
validated by reordering them. If the detector or chopper cannot support
such patterns, use existing acquisition and witness-channel analysis.
No extra correspondence now. No need for new infrastructure.

Reproduce: python modulation_design.py and focused unittest discovery.
All enumeration, noise and memory comparisons are rational arithmetic;
no new dependencies. Repo Search norm_inner_le_norm FOUND via gce-reserve
request e06469c0481e40ec8207d0e653ec1048, existing Cauchy-Schwarz evidence;
no new Lean proof. Historical corpus already inspected in prior iteration,
no private transcript data republished.
