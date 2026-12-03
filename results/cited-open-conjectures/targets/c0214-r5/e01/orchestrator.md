{
  "action": "team",
  "reason": "There is no evidence yet for either verdict. An exhaustive small-shape search gives a baseline, while two targeted searches can reach larger connected shapes where coefficient cancellation may first occur.",
  "hypothesis": {
    "idea": "Test three tracks in parallel: all connected skew shifted shapes in successively larger staircases; ribbons with varying horizontal and vertical run lengths; and shapes meeting the main diagonal whose deletion of one cell disconnects the row/column adjacency graph.",
    "why": "Disconnected components contribute multiplicatively, so any counterexample has a connected counterexample among its components. Ribbons and shapes with a separating cell can have many cells but relatively few intermediate strict partitions, making larger exact tests feasible.",
    "compute": "For each nonempty shape, let c_k count strict chains μ=ν₀⊊⋯⊊ν_k=λ in the interval of strict partitions. Choosing the k occupied values in a filling gives P(t)=|ShPP_{λ/μ}(t−1)|=Σ_k c_k binom(t,k). Compute c_k by interval DP. Check [t]P=Σ_k (−1)^{k−1}c_k/k first, then check every remaining coefficient exactly. For any negative coefficient, retain λ, μ, the chain counts, the degree, and the exact coefficient as a reproducible certificate."
  }
}
