# CV-QIAA: bounded verification of the Boltzmann-to-wave proposal

Prepared for Yuri Barzov. This is a bounded mathematical/computational check,
not a validation of physical hardware.

## Main result

Gemini's proposal contains two different kinds of statements:

1. A narrow stochastic-to-symmetric-operator construction. This survives a
   formal Lean check for a reversible two-state system.
2. Claims that a non-spreading optical head can replace the existing free-space
   kernel without changing its meaning. These do not follow automatically.

The main missing bridges are hidden-state marginalization, the location of the
modulus-square operation, and the physical mechanism that would measure a
relative phase.

## 1. Formal Lean witness

For rates `q(0,1)=b²` and `q(1,0)=a²`, the exact witness proves:

- detailed balance for weights `(a²,b²)`;
- `L 1 = 0` for the stochastic generator;
- the intertwining identity `H (D f) = -D (L f)`;
- symmetry of `H` under the two-state dot product;
- `H (D 1) = 0`.

This is the legitimate core of the square-root stationary-state construction.
It does not prove that the full CV-QIAA equations have this form, and it does
not prove real-time unitary Schrödinger evolution. The inverse of `D` is kept
explicitly conditional on nonzero parameters rather than hidden in notation.

## 2. Exact finite RBM check

For a two-visible/one-hidden toy RBM, the ordinary marginal is

`p(v) = sum_h p(v,h)`.

If one instead sums square-root amplitudes, one gets

`(sum_h sqrt(p(v,h)))²`,

which contains interference cross-terms. In the exact rational test, for visible
state `10`:

| quantity | value |
|---|---:|
| correct marginal | `104/113` |
| naive amplitude sum squared | `648/565` |
| difference | `128/565` |
| opposite hidden phase | `392/565` |

The first value is about `0.92`; the second is about `1.15`, so it cannot be a
probability. This is not numerical noise. It shows that the hidden variables
must either be traced out as probabilities or be given an explicit Hilbert-space
and phase/readout semantics.

## 3. Direct checks of the CV-QIAA formulas

- With `tau=1` and `Delta t=99999`, the quoted free-particle envelope is
  `1.00001000005e-5`. Replacing it by a constant one changes that far-distance
  factor by about `99999`. This is a new attention-head regime, not a neutral
  algebraic simplification.
- A global phase is invisible to intensity detection:
  `|(1+2i) exp(-i*0.73)|² = |1+2i|² = 5`.
- A relative phase inside a coherent-state overlap is visible: for
  `alpha_Q=alpha_K=2`, the overlap changes from `1` at zero phase to
  `exp(-16) ≈ 1.12535e-7` at phase `pi`.
- For a fixed diagonal unitary `U`, the proposed digital gauge identity was
  checked in ten complex samples; the maximum error was `2.26e-16`. This is a
  useful conditional algebraic identity, not proof that the optical device
  realizes the required `U` or that its ADC measures phase coherently.

## Questions for the next iteration

1. Are hidden states traced out, or are their amplitudes coherently summed?
2. Where exactly is the modulus square applied in the optical path?
3. What is the physical phase reference/interferometer?
4. What is the exact operator `U`, and what makes it unitary/Hermitian?
5. Can the v1.1 equations, seed, ADC settings, and forward code be supplied so
   that the checks can be run on the actual architecture rather than the toy?

Gemini's reasoning is therefore a useful hypothesis generator, but the current
workflow needs an independent execution-and-proof loop. In the observed setup
Gemini could formulate and search, but could not itself run this combination of
exact enumeration, Lean elaboration, negative controls, and repository QA.
