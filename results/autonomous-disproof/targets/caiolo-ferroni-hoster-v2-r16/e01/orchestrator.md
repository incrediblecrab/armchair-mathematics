{
  "action": "swarm",
  "reason": "At epoch 1, test several distinct flat-lattice structures in parallel. Exact computation is cheap for families with few flat types, so the search need not be limited to small ground sets.",
  "hypothesis": {
    "idea": "Prioritize truncations of direct sums of unequal uniform or projective geometries: the summands give contrasting interval counts, and truncation couples them. Independently test sparse paving matroids, graphic matroids with small separators, and untruncated projective geometries as controls.",
    "why": "The dual Chow recurrence depends on counts of chains of flats, not just counts of flats at each rank. These families vary the chain counts in different ways while retaining enough structure for exact computation.",
    "compute": "Write Z_a(s,t)=a^rho(s,t). The twisted kernel is Z_{-x}^{-1} Z_{-1}, so the definitions give A H*=Z_{-x}, where A(s,t)=(-1)^d(1+x+...+x^d) for d=rho(s,t). For each explicit matroid, fix t=top and solve this unitriangular system downward over Z[x], grouping flats by symmetry where possible. For each resulting polynomial, take its square-free part, remove any factor x, and use Sturm's theorem to count distinct negative roots. A count below the remaining degree is an exact failure certificate. Recompute any hit directly by Möbius inversion and the reduced-kernel recurrence before reporting it."
  }
}
