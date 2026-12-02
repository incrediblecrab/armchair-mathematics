{
  "action": "swarm",
  "reason": "Start with families that vary flat geometry at fixed rank and admit exact computation by symmetry. This gives broader evidence than testing small random matroids alone.",
  "hypothesis": {
    "idea": "Search for a failure in truncations of direct sums of unequal uniform matroids. In parallel, test nested matroids with large rank jumps and graphic matroids formed by gluing cliques of unequal sizes along a common clique.",
    "why": "These families allow some upper intervals to grow much faster than others. Varying that imbalance at fixed rank tests a regime that uniform matroids and projective geometries alone cannot probe.",
    "compute": "Prioritize ranks 5–10. Write Z(q)_{st}=q^{rho_st}. The definitions give K=(chi^rev)^sgn=Z(-x)^{-1}Z(-1), hence A H*=Z(-x), where A_{st}=(-1)^d(1+x+...+x^d) for d=rho_st. Solve this triangular recurrence exactly, grouping flats by symmetry with their multiplicities. For each polynomial, use Sturm's theorem on its square-free part: fewer distinct roots in (-infinity,0] than its degree certifies failure. Recompute any candidate directly by Möbius inversion and Definition 2.4."
  }
}
