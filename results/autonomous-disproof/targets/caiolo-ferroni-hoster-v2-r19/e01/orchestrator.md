{
  "action": "swarm",
  "reason": "There is an exact recurrence requiring only counts of upper flats by type. It supports both exhaustive small-matroid tests and searches at parameters far beyond explicit lattice enumeration.",
  "hypothesis": {
    "idea": "Test three contrasting regimes: small catalogued matroids as a baseline; truncations of direct sums of uniform matroids with very unequal summand sizes; and sparse paving matroids at the extremes of feasible circuit-hyperplane counts.",
    "why": "The truncations can produce highly unequal upper-interval types, while sparse paving changes the hyperplane layer without changing the lower layers. Both allow systematic variation rather than relying on random samples.",
    "compute": "Write Z_q(s,t)=q^rk(t/s). The twisted kernel is Z_{-x}^{-1} Z_{-1}, so the definitions give ((Z_{-1}-x Z_{-x})/(1-x)) H*=Z_{-x}. Thus, for fixed top t, initialize h(t)=1 and compute downward: h(s)=(-x)^d-sum_{s<w<=t} (-1)^k(1+x+...+x^k)h(w), where d=rk(t/s) and k=rk(w/s). Group w by type when possible. For each candidate, compare the degree with the exact Sturm count of nonpositive roots, accounting for multiplicities by square-free factorization. Retain only explicitly realizable matroids; verify any hit independently by the original Möbius-kernel inversion."
  }
}
