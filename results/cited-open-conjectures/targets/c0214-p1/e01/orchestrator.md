{
  "action": "team",
  "reason": "Start with an exhaustive small-shape baseline and two searches that can reach much larger shapes. Restrict to connected shapes: the counting polynomial factors over components, so any failure has a connected witness.",
  "hypothesis": {
    "idea": "Test three possibilities in parallel: (1) a small connected counterexample; (2) a counterexample of width two or three with arbitrarily long rows; (3) a counterexample where varying the inner partition changes how a skew upper region meets a straight shifted tail.",
    "why": "Bounded width makes exact counting feasible beyond the exhaustive range. The third search targets a specifically shifted feature: the left endpoint of row i is i+μ_i, which starts moving right once μ_i vanishes.",
    "compute": "For each candidate of size N, use the interval of strict partitions [μ,λ]. Set F₀(ν)=1 if ν=μ and 0 otherwise, and Fₖ(ν)=Σ_{μ⊆η⊆ν} Fₖ₋₁(η). Then Fₜ(λ) counts exactly the requested fillings: the t successive diagram differences receive labels 0 through t−1. Interpolate from t=0,…,N over the rationals and test every monomial coefficient. Retain the explicit partitions, negative coefficient, and interpolation values for any hit."
  }
}
