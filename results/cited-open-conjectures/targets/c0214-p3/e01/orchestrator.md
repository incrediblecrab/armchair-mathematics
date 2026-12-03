{
  "action": "team",
  "reason": "Start with an exhaustive small-shape baseline and two searches that can reach larger shapes. All three can use the same exact certificate without relying on numerical interpolation.",
  "hypothesis": {
    "idea": "Test three regimes in parallel: (1) connected skew shifted shapes in small staircases; (2) shapes with a long first row, fixing the lower rows and varying the inner partition; (3) thin connected shapes whose skew boundary has many corners and whose cells meet the main diagonal in at least two places.",
    "why": "Disconnected shapes factor over components, so a smallest counterexample must be connected. The long-row and many-corner searches probe different ways a negative coefficient might first appear beyond the exhaustive range.",
    "compute": "For each nonempty candidate, form the inclusion interval [μ,λ] of strict partitions. Compute c_k(ν), the number of strict k-step chains from μ to ν, by c_0(ν)=1 if ν=μ and 0 otherwise, and c_{k+1}(ν)=Σ_{μ⊆ρ⊊ν} c_k(ρ). A filling with k distinct entries gives exactly such a chain of sublevel shapes and a choice of k labels from t, so the target polynomial is Σ_k c_k(λ) binom(t,k). Check every monomial coefficient in exact arithmetic. Retain λ, μ, the chain counts, and the degree and exact value of any negative coefficient; otherwise record the bounds actually exhausted."
  }
}
