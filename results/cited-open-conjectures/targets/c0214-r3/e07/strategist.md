[
  {
    "idea": "Test whether the free-start determinant miscounts fillings with tied diagonal entries. Use λ=(m,8,6,4,2,1), μ=(8,1), for m=10,11,12.",
    "why": "The last fixed start, all four free starts, and the last sink lie on x=1. The last path has no east step, so its vertical segment alone must enforce the filling constraint. Conditioning on the diagonal can expose an error that cancels in the total count.",
    "compute": "For t=2,3,4 and every weakly increasing diagonal tuple (e₃,e₄,e₅,e₆) in {0,…,t−1}, count fillings row by row, comparing entries in their actual shifted columns. Compare with the determinant for starts (8,1),(1,2),(1,3+e₃),…,(1,6+e₆) and sinks (λⱼ,t+j−1). Use binom(Δx+Δy,Δx) for each path count, zero if either displacement is negative.",
    "progress_signal": "An unequal pair of integers identifies a specific failed diagonal constraint. It is not a counterexample unless the endpoint slope is negative: certify that independently by listing the strict ideal-chain counts C_h and evaluating Σ_h (−1)^(h−1)C_h/h."
  },
  {
    "idea": "Test the sign of each omitted-base cofactor separately. Take μ=(6) and λ=(11,7,5,4,3), first without and then with a final part 2.",
    "why": "These give four and five free starts, respectively. Comparing only the total correction cannot distinguish two cofactor sign errors that cancel. The omitted heights can be identified directly from fillings, without a determinant.",
    "compute": "Put r=1, k=ℓ(λ)−r, d=|λ|−|μ|. Count fillings by the set S of indices h in {1,…,k−1} for which r+t+h is absent from the diagonal heights i+eᵢ. For t≥k, only the largest k−1 labels can hit a base height. Split off those labels as an upper filter and use ideal DP on the remaining cells. Each class count D_S(t) then has degree at most d, so interpolate at t=k,…,k+d. For S={h}, compare D_S′(0) with (−1)^(1+i) times the integral of (1−u)u⁹(1−2u)aᵢ(u) on [0,1], where i=h+2 is the omitted pivot and aᵢ is computed from U.",
    "progress_signal": "The controls are D_∅′(0)=1/110 and D_S′(0)=0 for |S|≥2. A singleton mismatch identifies the precise cofactor to revisit. Only a negative sum over all S, confirmed by strict chains, refutes the conjecture."
  },
  {
    "idea": "Test whether the residual sign bound fails where the last fixed pivot drops from 5 to the first free pivot at 1. Use μ=(9,7,5) and λ=(12,9+e,7+f,5+g,4,2,1) for all e,f,g in {0,1}.",
    "why": "Each switch changes a fixed pivot from λⱼ=bⱼ to λⱼ=bⱼ+1. At equality the recurrence has an empty tail; one cell later it has a single term. These eight cases isolate the cutoff convention rather than searching for another small positive slope.",
    "compute": "Construct a=P U⁻¹ over Q[u] and compute each Gⱼ(c) directly by subtraction, not by the recurrence under test. Compare it with the claimed tail sum for bⱼ≤c≤λⱼ. On the stated domain c≥max(1,r+2−j) up to λⱼ, check 0≤Gⱼ(c)≤Hⱼ(c) throughout 0<u<1 by clearing positive denominators and isolating real roots. Compute the eight endpoint slopes independently from strict chains.",
    "progress_signal": "A nonzero recurrence residual or a rational u witnessing a sign failure locates a gap in the bound; a negative chain slope is the separate certificate required for a counterexample. The evidence currently favors positivity, so exact agreement strengthens the proof audit rather than establishing a new theorem."
  }
]
