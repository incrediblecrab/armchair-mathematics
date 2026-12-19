{
  "action": "deepen",
  "reason": "Exhaust the first open boundary, λ₂=10, while testing a possible explanation for the positive numerators at λ₂≤9. A change of basis can turn mixed-sign moments into a sum of positive beta integrals and certify every first-row length at once.",
  "hypothesis": {
    "idea": "For a connected core, let a_r=A_r[μ,β], e=max{r:a_r≠0}, and Q(x)=Σ_r a_r x^r. Test whether Q has nonnegative degree-e Bernstein coefficients B_k=Σ_{r≤k} a_r binom(k,r)/binom(e,r).",
    "why": "The moment formula gives H(L)=∫₀¹(1−x)^L Q(x) dx. Thus H(L)∏_{j=1}^{e+1}(L+j)=Σ_k B_k binom(e,k)k!∏_{j=1}^{e−k}(L+j). Nonnegative B_k would explain the observed nonnegative monomial coefficients, not merely the sign at integer lengths.",
    "compute": "Test the basis change on small known cores first, then compute the b=10 recurrence for β=(10,ν), λ=(11+L,β), and every admissible μ with μ₁≤10. Use addable-cell zeta sweeps and their inverses rather than dense matrix products. If any B_k is negative, do not discard the core or report a witness: use exact real-root isolation on its numerator to test the nonnegative integer lengths in each negative interval. For a hit, independently count strict chains C₁,…,C_d on the resulting explicit interval and report the negative integer Σ_k(−1)^{k−1}C_k·lcm(1,…,d)/k."
  }
}
