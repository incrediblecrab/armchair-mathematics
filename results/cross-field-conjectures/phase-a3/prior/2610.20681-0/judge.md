{
  "verdict": "settled",
  "flags": [
    {"id":"arXiv:2610.10545","kind":"settles","why":"The abstract claims that for every n ≥ 2 the maximum of the stated functional on K_n is exactly 2 − n!/n^n and that only the matrix with every entry 1/n attains it."},
    {"id":"10.48550/arxiv.2610.10545","kind":"settles","why":"This is the DataCite record for the same preprint claiming both the sharp bound and the unique equality case for every n ≥ 2."},
    {"id":"arXiv:2606.01531","kind":"same or special case","why":"It claims the sharp bound and unique uniform maximizer for every n ≥ 17, leaving smaller dimensions outside its result."},
    {"id":"10.48550/arxiv.2606.01531","kind":"same or special case","why":"This records the same proof restricted to dimensions n ≥ 17."},
    {"id":"arXiv:2607.29191","kind":"same or special case","why":"For n = 4 it bounds 61/32 − Φ(A) below by a positive multiple of the squared distance to the uniform matrix, giving both the bound and uniqueness in that dimension."},
    {"id":"10.48550/arxiv.2607.29191","kind":"same or special case","why":"This records the same quantitative proof for n = 4 only."},
    {"id":"arXiv:2312.00464","kind":"same or special case","why":"It states Dittert’s conjecture, reports earlier proofs for n = 2 and 3, and claims a proof for n = 4; its n = 6 result concerns Lih–Wang instead."},
    {"id":"10.48550/arxiv.2312.00464","kind":"same or special case","why":"This records the same paper stating the full conjecture and claiming the Dittert result in dimension four."},
    {"id":"https://github.com/lefttosolve2/open-math-agents/pull/3053","kind":"same or special case","why":"It formalizes the inequality and uniqueness for every positive order but explicitly says the main proof is a Lean `sorry`."},
    {"id":"https://github.com/lefttosolve2/open-math-agents/pull/16024","kind":"same or special case","why":"It links the same Dittert problem as PR 3053, but the local-check notice does not say that a proof was supplied."},
    {"id":"10.5281/zenodo.21902861","kind":"related","why":"The claimed Cheon–Hwang proof covers 2 ≤ k < n, while the record identifies Dittert as the separate k = n case without claiming a proof of that case."},
    {"id":"10.5281/zenodo.21902860","kind":"related","why":"This reproduction-kit record likewise distinguishes the proved range k < n from the Dittert case k = n."},
    {"id":"10.5281/zenodo.24135749","kind":"related","why":"It gives numerical witnesses and upper bounds on the quadratic stability constant for Φ, not a lower bound proving that Φ(A) is strictly smaller away from the uniform matrix."},
    {"id":"10.5281/zenodo.24135750","kind":"related","why":"This records the same stability study, whose stated bounds do not establish or refute the unique maximum."},
    {"id":"10.48550/arxiv.1808.00016","kind":"related","why":"It uses the same products of row and column sums but conjectures an upper bound on the permanent of singular matrices, a different inequality."},
    {"id":"10.5281/zenodo.24221250","kind":"related","why":"This records the bounded-rank permanent conjectures rather than a bound on Dittert’s functional."},
    {"id":"10.5281/zenodo.24221251","kind":"related","why":"This likewise compares the permanent with products of row and column sums under a rank restriction, not through the stated functional."},
    {"id":"https://github.com/1337isnot1337/solved-conjectures/issues/145","kind":"related","why":"The proposed proof concerns Malek’s subpermanent inequality under Conjecture 3 in the same survey, not Dittert’s Conjecture 28."},
    {"id":"10.5281/zenodo.22927880","kind":"related","why":"It compares the permanent of a doubly stochastic matrix with that of its Marcus–Minc transform, not the value of Φ on K_n."},
    {"id":"10.5281/zenodo.22927879","kind":"related","why":"This records the same transform inequality on doubly stochastic matrices rather than Dittert’s maximization result."},
    {"id":"arXiv:2608.13025","kind":"related","why":"Its counterexample concerns tie points for permanent minimizers on doubly stochastic faces, not a violation of the Dittert bound or its equality condition."},
    {"id":"https://github.com/1337isnot1337/solved-conjectures/issues/139","kind":"related","why":"It coordinates research on Minc’s list but neither identifies a result for Conjecture 28 nor claims a solution."}
  ],
  "note":"The verdict reflects one preprint’s explicit full-proof claim, not independent verification; for n = 1 the statement holds directly because [1] is the only admissible matrix."
}