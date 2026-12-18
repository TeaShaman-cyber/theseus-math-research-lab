# Checks of the concrete CV-QIAA simplification claims

This note is tied to Yuri's 16 December email, not to a generic
Schrödinger analogy. The probe checks the formulas quoted there with
deterministic arithmetic and complex scalars.

## Results

- With tau=1 and Delta t=99999, the free-particle envelope is
  1.00001000005e-5. Replacing it by a constant one changes that far-distance
  factor by about 99999. The non-spreading head is therefore a different
  kernel/regime, not an algebraically neutral simplification of the old one.
- A global phase is invisible to intensity readout:
  |(1+2i) exp(-i*0.73)|^2 = |1+2i|^2 = 5. This phase cannot encode distance
  once the detector applies a modulus square.
- Relative phase inside a coherent-state overlap is visible. For
  alpha_Q=alpha_K=2, the overlap intensity is 1 at angle zero and exp(-16)
  (about 1.12535e-7) at angle pi. The phase must therefore live inside a
  relative-mode/interference operation, not as a global post-factor.
- For a fixed diagonal unitary U, the identity
  q_i^* U^(i-j) k_j = (U^(-i)q_i)^* (U^(-j)k_j)
  holds in 10 deterministic complex samples with maximum error
  2.26e-16. This supports a digital gauge transform, but it is conditional on
  a fixed unitary U and does not establish that the optical device implements
  U or that the resulting intensity kernel remains the original one.

## Engineering disposition

The useful part is narrow:

1. keep the current dispersive and non-spreading heads as separate kernels;
2. if a coherent head is introduced, specify whether phase is measured before
   intensity detection or through an explicit relative interferometer;
3. prove the exact gauge conditions for any fixed-unitary shortcut;
4. do not claim that a constant envelope preserves the v1.1 free-space kernel.

The first three bullets are independently checked in cv_qiaa_claims.py. They
are model-level facts, not a hardware validation or a proof of CV-QIAA.
