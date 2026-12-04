{
  "action": "team",
  "direction": null,
  "reason": "A proof of P can afford a polylogarithmic loss in the arity: under k-fold balanced block composition, that loss grows polynomially in k, while any violation of the sharp bound grows exponentially. On the counterexample side, the 16-bit septic profile is concrete enough to test for an actual truth table.",
  "hypothesis": {
    "idea": "Target A² ≤ K d (1 + log n)^K for balanced Boolean gates, where A is the singleton sum. Use two-point Boolean constraints rather than layer means alone.",
    "why": "The permutation-averaged matrix M(x,y) = Eσ[f(σx)f(σy)] retains A² as a linear objective. It has diagonal one, Fourier degree at most d in each argument, and satisfies Boolean triangle inequalities. These constraints survive symmetrization without relaxing f to an arbitrary bounded-real function.",
    "compute": "Split three ways: (1) Build the pair-moment program indexed by |x|, |y| and |x∩y|. Start at (n,d)=(16,7), separate violated triangle inequalities, and seek an exact dual whose bound extends in n and d. (2) Independently test realizability of 32(A₁,A₃,A₅,A₇)=(85,−199,255,−173) using antipodal truth-table variables and an integer Walsh-transform circuit; check any witness by exact transform. (3) Formalize the polylog-loss reduction in Lean: prove block iteration gives A^k and degree at most d^k, take kth roots, then use the odd lift for unbalanced inputs."
  }
}
