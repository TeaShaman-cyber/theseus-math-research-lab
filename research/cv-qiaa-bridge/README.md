# CV-QIAA bridge: smallest formal witness

This is a deliberately small checkpoint for Yuri's proposed passage from a
Boltzmann/stochastic description to a Schrödinger-like operator. It is not a
claim that the CV-QIAA hardware already implements real-time quantum
mechanics.

## Scope and epistemic status

- **FACT (bounded witness):** for a two-state reversible generator with rates
  `q(0,1)=b²` and `q(1,0)=a²`, the weights `(a²,b²)` satisfy detailed balance.
- **FACT (formalized):** the integer operator `H` below intertwines with the
  generator on the scaled vector `D f`, and `psi = D 1` is in the kernel of
  `H`. The Lean file checks these statements.
- **FACT (independent arithmetic check):** the concrete choice `a=1,b=2`
  gives `L=[[-4,4],[1,-1]]`, `H=[[4,-2],[-2,1]]`, `H psi=0`, and spectra
  `{0,5}` and `{0,-5}` respectively. The Python probe reproduces this with
  exact rational arithmetic.
- **UNKNOWN:** whether Yuri's full CV-QIAA equations implement the same
  generator, whether all required rates are reversible, and whether the
  optical readout preserves a unitary real-time evolution.

The companion probe also includes a negative control: keeping D=diag(1,2)
while changing the rates to 3 and 1 leaves H(D 1)=0 but makes H
non-symmetric. A kernel vector alone is therefore not enough; detailed balance
is a real obligation.

## What this does and does not prove

The proof uses the intertwining identity

```text
H (D f) = - D (L f)
```

and `L 1 = 0`, hence `H (D 1) = 0`. With nonzero `a` and `b`, this is the
usual square-root stationary-state construction and can be rewritten as a
similarity transform using `D⁻¹`. The current witness intentionally leaves the
inverse/nonzero lemma explicit rather than smuggling it in as an assumption.

This is an imaginary-time/stochastic correspondence. It is not, by itself,
the real-time Schrödinger equation `i ∂t ψ = H ψ`; the latter additionally
needs a Hermitian operator, a complex state space, and a unitary evolution
argument. The next falsifier is therefore to compare Yuri's actual optical
update/readout map against these three requirements.

## Reproduction

The Lean witness was checked on the existing pinned Lean/mathlib runner used
by `nikos-proof-space-source` (Lean `v4.37.0-rc1`, mathlib revision
`7dde1da6462d490beca415534c082b4f0435c9a9`). From that checkout:

```sh
lake env lean /home/exedev/work/cv-qiaa-bridge-lab/research/cv-qiaa-bridge/core.lean
python3 /home/exedev/work/cv-qiaa-bridge-lab/research/cv-qiaa-bridge/experiment.py
python3 /home/exedev/work/cv-qiaa-bridge-lab/research/cv-qiaa-bridge/rbm_probe.py
python3 /home/exedev/work/cv-qiaa-bridge-lab/research/cv-qiaa-bridge/cv_qiaa_claims.py
```

The finite RBM amplitude check and its interpretation are documented in
rbm_probe.md. It is intentionally a separate witness from the two-state
detailed-balance proof: one checks hidden-variable marginalization, the other
checks the stochastic-to-symmetric operator bridge.
The files are on an unpushed research branch research/cv-qiaa-bridge.
