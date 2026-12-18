# Finite RBM amplitude sanity check

The probe in rbm_probe.py enumerates a two-visible/one-hidden binary RBM.
It uses base 4 for the unnormalised Gibbs weights, so every square-root
amplitude is rational and the check is exact.

The run produced:

- 8 joint states and partition function Z = 565/2;
- sum of squared amplitudes = 1;
- the ordinary hidden marginal identity holds exactly;
- naive hidden-amplitude summation does not reproduce that marginal;
- adding a relative sign (a minimal phase surrogate) changes the result again.

For example, at visible state 10:

| quantity | exact value |
|---|---:|
| Gibbs marginal p(v) | 104/113 |
| (sum_h sqrt(p(v,h)))² | 648/565 |
| difference | 128/565 |
| (sqrt(p(v,0)) - sqrt(p(v,1)))² | 392/565 |
| phase-aware difference | -128/565 |

The first mismatch is not a numerical error: it is the cross term between
hidden configurations. The signed case shows that a phase/interference rule
is extra structure; it is not determined by the classical Gibbs distribution.

This gives Yuri a concrete obligation for the full construction:

1. specify whether hidden variables are traced out (sum of probabilities) or
coherently eliminated (amplitude sum);
2. if the latter, specify the phase register and its physical readout;
3. show that the optical update is a valid Hermitian/unitary evolution when a
real-time Schrödinger interpretation is claimed.

This probe is a falsifier for the shortcut “replace p by sqrt(p) and sum the
hidden states.” It does not falsify a correctly specified enlarged Hilbert
space with an explicit partial trace.
