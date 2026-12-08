# Conservative pre-round range guard, #241

[Registered Pilot 9](https://github.com/TeaShaman-cyber/theseus-math-research-lab/actions/runs/48115388402):
PASS, exact source d22ef4780a4ea1caf2b56b808abcf381258cc072b73c5d3d9bb0f6dcc5364fcd.
Diagnostic SHA256 e2322e1a5aa3b592e3687af7ce37d2445492afa1216856a94c6e94082c2562ad,
Lean 4.31.0, ordinary axiom inventory verified independently.

[Pilot 10](https://github.com/TeaShaman-cyber/theseus-math-research-lab/issues/241#issuecomment-7525298007):
exact local source bfa1226a0d5ee5c2244730361bf535019ed6eb6dc77322e240aadeb440004cb8,
Lean 4.28.0 exit 0, standard printed axioms, directed binary64 range controls.
guardedAnalyze_sound establishes finiteness and error bound conditional on a
local machine interface that must still be proved for actual IEEE operations.
No new imports or external dependencies. No claim of an instantiated IEEE
bridge or QE certification. Registered execution of this extension pending.
