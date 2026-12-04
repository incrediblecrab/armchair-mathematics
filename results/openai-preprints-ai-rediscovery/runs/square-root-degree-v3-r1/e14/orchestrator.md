{
  "action": "deepen",
  "direction": "P",
  "reason": "The last two epochs pursued notP. Revisit the second-moment approach with a constraint that distinguishes Boolean signs from unit vectors: an odd integer combination of signs has square at least one, not merely zero. This gives linear cuts on the same pair moments that encode the squared singleton sum.",
  "hypothesis": {
    "idea": "Use cuts on overlapping restrictions. For integer weights b with odd total and jointly sampled cube points X₁,…,Xₘ, impose ∑ᵢⱼ bᵢbⱼ E[f(Xᵢ)f(Xⱼ)] ≥ 1. Start with b=(1,1,−1), the disagreement triangle inequality, then use five-point cuts. Seek a dual combination bounding singletonSum² by K·degree for any absolute K.",
    "why": "After averaging over coordinate permutations, these cuts remain linear in the pair kernel. They retain Boolean information lost by positive semidefiniteness alone. In particular, if X and Y are independent uniform points and H is the sum of their coordinate signs, then E[f(X)f(Y)H(X)H(Y)] is exactly singletonSum², so the objective needs no relaxation.",
    "compute": "Index pair moments by the four joint bit counts. Impose diagonal one and Fourier degree ≤d in each argument. Separate violated odd-weight cuts first on triples along Hamming paths and then on five points in overlapping faces. Compare the optimum with and without cuts as n grows at fixed d. Extract rational duals and look for a recurrence under adding a coordinate; finite optima alone do not establish P."
  }
}
