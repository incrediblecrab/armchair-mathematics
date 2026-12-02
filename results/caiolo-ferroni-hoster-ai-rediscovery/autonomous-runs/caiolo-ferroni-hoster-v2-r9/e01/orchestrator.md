{
  "action": "swarm",
  "reason": "No family is favored yet. Ranks 5 and 6 offer a cheap exact test: writing H*(x) = (1+x)^(r-1) G(x/(1+x)^2), a negative discriminant of the quadratic G certifies nonreal zeros.",
  "hypothesis": {
    "idea": "Test matroids with sharply different contractions at the same rank: Schubert matroids with unequal block sizes, truncations of direct sums of unequal uniform matroids, and graphic matroids formed by gluing cliques of unequal sizes along a common edge.",
    "why": "The incidence recurrence combines the polynomials of these contractions. Each contraction polynomial can be real-rooted without their combination being real-rooted. Block symmetries let the search vary the imbalance without enumerating every flat.",
    "compute": "Sweep ranks 5 and 6 first, then higher ranks. Set Z_q(s,t)=q^d for rank difference d. The definitions give K=Z_{-x}^{-1}Z_{-1} and ((Z_{-1}-x Z_{-x})/(1-x)) H*=Z_{-x}. Solve this unitriangular system over the integers, grouping flats by symmetry with exact multiplicities. Use the discriminant screen where applicable and exact Sturm counts otherwise. For any hit, retain the explicit parameters and independently recompute H* by Möbius inversion and the original reduced-kernel recurrence."
  }
}
