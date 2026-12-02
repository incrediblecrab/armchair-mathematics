{
  "action": "swarm",
  "reason": "Start with structured families in parallel. Large projective geometries give a specific place to look: after normalization, their dual Chow polynomials approach a polynomial with a multiple root at −1. A perturbation near that root is more promising than a blind search through small matroids.",
  "hypothesis": {
    "idea": "Test truncations, principal extensions, and single-point deletions of projective geometries first. Independently test nested matroids with unequal block sizes and sparse paving matroids with explicit circuit-hyperplane sets.",
    "why": "For a rank-d projective interval, the reduced dual kernel is ∏_{i=1}^{d−1}(q^i x−1). In the chain expansion for rank r, the contribution of chains with any fixed sequence of rank jumps, divided by q^{r(r−1)/2}, tends to x^{r−length}. Summing gives (1+x)^{r−1}. The key question is whether a realizable perturbation splits those coincident roots off the real axis.",
    "compute": "Prioritize ranks 5 and 6. With K=(χ^rev)^sgn, compute H_ss=1 and H_st=Σ_{s<u≤t}[K_su/(x−1)]H_ut in exact arithmetic, grouping equivalent intervals. Write H=(1+x)^{r−1}Γ(x/(1+x)^2); in these ranks Γ is at most quadratic, so a negative discriminant is an exact failure certificate. For any hit, retain the explicit matroid and parameter and independently recompute H from the lattice of flats."
  }
}
