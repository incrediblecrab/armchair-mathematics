{
  "action": "deepen",
  "reason": "Size 13 is the first unresolved size. An all-k sweep there tests for a smallest counterexample without guessing its shape. Equal-length pairs need no new computation: deleting a common first column preserves the monic transition coefficient in that many variables, and restoring it multiplies the normalized coefficient by the t-integers of the deleted cells.",
  "hypothesis": {
    "idea": "A first failure at size 13 must have λ dominating μ, ℓ(λ)<ℓ(μ), k≥2, and a pair not already certified by complementation.",
    "why": "The column reduction takes equal-length pairs to certified smaller sizes. For the remaining pairs, a single bivariate numerator per pair tests every k, including failures invisible at k=2,3.",
    "compute": "Compute the size-13 HHL numerator matrix and cross-check at k=2,3 by Schur Gram–Schmidt. For each uncovered pair, apply exact division through k=deg_t(A)+2 and the band/gap checks beyond it. If a forward difference is negative, inspect the actual coefficient polynomial rather than treating that difference as a failure. Report a counterexample only with explicit (λ,μ,k,d) and an independently verified negative integer [t^d]Cλμ(k)."
  }
}
