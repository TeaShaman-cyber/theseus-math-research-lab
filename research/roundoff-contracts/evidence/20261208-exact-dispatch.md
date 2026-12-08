# Checked exact graph dispatch — #241

Prior registered tableUlpRefine_eq acceptance: run 48167209916,
artifact 16218409682, probe 8fd19b23b5a03e29891ca4dc7d399735b953725daacd8197b1c9b502eeda363f,
diagnostic 49b09f7d7c4935ce74d02236a21c672387a247265510c4e3b54ed06df3aa4e70.
All 94 axiom inventories checked, exit0; receipt 7532122283.
Recover exact locally accepted conversion and vector/graph dispatch
extensions (7531643835, 7531957602, 7532010518).
Original mixed-model dispatchGuarded_exact proves identical budgets and
rejections, conditional on graph rank and dyadic parameter functions.
Local complete source SHA256
9d483d67518550aceaeb0da64e384de3a70ef98d5508b163313f5c1ab27cecd3.
New IEEE candidate uses checked round-trip conversion of all finite prefix
centers/radii and the three format constants u, eta and max finite.
On any conversion miss it calls ulpRefine unchanged. On success it uses
tableUlpRefine. Proposed dispatchUlpRefine_eq removes the prior explicit
parameter-projection premises by deriving them from checkedVector_sound.
Rank hypothesis remains. Conversion completeness not required for safety.
No adaptive second pass. Binary64 controls cover successful format
conversion, dyadic and non-dyadic input equality, alias zero and rejection.
Registered full proof acceptance required; no new dependencies or tooling.

Mixed-model timing: 40 graphs initially showed no clear speedup
(7532067961), expanded 120 graphs / seven repetitions showed
1.2423979933350318x median speedup (7532097947) with exact equality.
No complete half-ULP timing or compiled native claim. Source hash
a535a125b925a4d4a8190fcf4e655238e848532ddd2f08a4e6689b10c4138c4e.
