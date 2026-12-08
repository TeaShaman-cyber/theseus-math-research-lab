# Checked dispatch of prepared selective IEEE analysis — #241

Prior preparedTableRefine_eq accepted: run 48180605973, artifact
16226741232, probe 73394c8678da29833af5b59a9a96d5696f6c8602bd28aa6f6170b47d038b281c,
diagnostic 476ea2c0892a0b734a083a9a7b0c5685f16e1d34cb3b61398cbf1b682333f889;
154 ordinary axiom inventories, exit0; receipt 7533837438.

Recover local nonnegative budget and finite-prefix congruence proofs
from 7533771502 and 7533746209 by exact source hashes.
New candidate ieeeBeta_nonneg derives fixed local budget nonnegativity
from in-prefix input radii and format scalars, without trace witnesses.
adaptiveRefine_inputs_congr establishes invariance under changes outside
the finite input prefix. dispatchPreparedRefine checks exact conversion
of all in-prefix box centers and radii and three format constants;
conversion failure retains adaptiveRefine true unchanged. On success
the array-backed selective pass uses exact rational budgets and
prepared dyadic forward tables. The proposed dispatchPreparedRefine_eq
needs only graph rank and nonnegative in-prefix input radii, not manual
format projection/nonnegative budget witnesses. The original IEEE
soundness theorem can be transferred through equality with its
existing IEEE format and trace premises. Four directed controls cover
dyadic, non-dyadic, alias and overflow behavior. No conversion
completeness claim. No new dependencies, registry, verifier changes
or measured speedup. Registered full-source proof acceptance required.
Candidate probe SHA256
973749f38cf5b9c036e52741a9f294f823cbfa718d25838f4c52df9442643fde.
