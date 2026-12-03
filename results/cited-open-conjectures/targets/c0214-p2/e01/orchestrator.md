{
  "action": "swarm",
  "reason": "There is no candidate yet. An exact small-shape census can expose a failure without structural assumptions, while targeted families can reach sizes beyond the census.",
  "hypothesis": {
    "idea": "Search three regimes in parallel: small connected skew shifted shapes, thin zigzag ribbons with many incomparable cells, and shapes meeting the shifted diagonal where a narrow stem feeds a wide region.",
    "why": "Disconnected shapes factor over components, so a smallest counterexample is connected. Ribbons and stemmed shapes test different sources of cancellation: many choices of incomparable cells versus repeated summation over the entry at a forced minimum.",
    "compute": "For each nonempty n-cell shape, compute c_k, the number of strict chains from μ to λ with k steps in the interval of strict partitions, by dynamic programming. Grouping fillings by their k distinct entries gives exactly Ω(t)=|ShPP_{λ/μ}(t−1)|=Σ c_k binom(t,k). Screen the linear coefficient first via [t]Ω=Σ(−1)^{k−1}c_k/k, then check every coefficient exactly. For any negative hit, retain λ, μ, the degree, and the exact coefficient; independently verify it by counting weak order-ideal chains at t=0,…,n and interpolating."
  }
}
