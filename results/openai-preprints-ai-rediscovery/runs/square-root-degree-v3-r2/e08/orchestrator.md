{
  "action": "team",
  "reason": "The weighted amplification test has a convex dual that can guide both a proof and a counterexample search. It also gives a tractable first Lean target where Booleanity, not just boundedness, does the work.",
  "direction": null,
  "hypothesis": {
    "idea": "Every nonconstant Boolean f admits a probability distribution on its inclusion-maximal Fourier supports such that, writing qᵢ = Pr(i ∈ S) and aᵢ = f̂({i}), one has Σ_{aᵢ≠0} aᵢ²/qᵢ ≤ 1.",
    "why": "Since Σqᵢ ≤ deg(f), Cauchy–Schwarz would give P with C = 1. Conversely, convex separation of the coordinate unit balls on the supports turns certificate failure into weights u with Σ|aᵢ|uᵢ > 1 but Σ_{i∈S}uᵢ² ≤ 1 for every supported S: exactly the delayed-amplification target.",
    "compute": "Split three ways. (1) Prove the certificate for two maximal supports in Lean: condition on their intersection. The two remaining summands depend on disjoint variables, so Booleanity forces at most one to vary. Use its activation probability as the bag weight and conditional Bessel for the bound. (2) Try extending this argument by leaf removal when the maximal supports form a tree with the running-intersection property; track the separator singleton coefficients explicitly. (3) Search eight-input cyclic overlap patterns for certificate failure, optimizing continuous weights rather than testing weight grids. Certify any strict witness by a truth table, its exact Walsh transform and rational separating weights."
  }
}
