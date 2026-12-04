{
  "action": "swarm",
  "reason": "The conjecture can fail only upward: when kn < D(G), a minimal zero-sum sequence of length D(G) padded with kn−1 zeros has length kn+D(G)−1 but no kn-term zero sum. Thus the target is a sequence of that same length avoiding a kn-term zero sum for some k ≥ ⌈D(G)/n⌉.",
  "hypothesis": {
    "idea": "Search first where kn = D(G). Test binary linear codes with a missing weight, sparse-support sequences over odd p-groups, and lifts from quotients as independent constructions.",
    "why": "At kn = D(G), the padding obstruction has just ceased to work. Elementary abelian groups C_p^(p+1) realize this boundary exactly: D(G) = 1+(p+1)(p−1) = p² and k = p.",
    "compute": "For binary groups, seek a parity-check matrix with r rows and 2k+r columns whose kernel has no word of weight 2k. For other candidates with multiplicities m_g, certify that the coefficient of x^(kn)e_0 in ∏_g(1+x e_g)^(m_g) is zero in ℤ[G][x]. Record the explicit columns or multiplicities, total length, and exact D(G) for any hit."
  }
}
