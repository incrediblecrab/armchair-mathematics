{
  "action": "team",
  "reason": "There is no candidate yet. A bounded exhaustive search gives a baseline, while two family searches can reach larger shapes where cancellation may first produce a negative coefficient.",
  "hypothesis": {
    "idea": "Test three regimes in parallel: all connected skew shifted shapes with λ₁ ≤ 9; long, fixed-width bands truncated by the shifted diagonal; and a long first row attached to a fixed small skew core.",
    "why": "A finite search can miss a late sign change in either length parameter. The linear coefficient is a useful first target because it is an alternating sum, but a positive linear coefficient does not rule out failure in higher degrees.",
    "compute": "For n = |λ/μ|, let c_k count strict chains μ = ν₀ ⊊ ⋯ ⊊ ν_k = λ of strict partitions. Compute these by interval dynamic programming. The sublevel sets of a filling give P(t) = |ShPP_{λ/μ}(t−1)| = Σ_k c_k binom(t,k): choose the k labels at which the shape grows. Screen [t]P = Σ_{k≥1}(−1)^{k−1}c_k/k, then check every coefficient exactly. For any negative coefficient, retain λ, μ, its degree, its exact value, and the chain counts for independent verification."
  }
}
