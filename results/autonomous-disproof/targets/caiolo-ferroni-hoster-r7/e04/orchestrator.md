{
  "action": "deepen",
  "reason": "The graphic matroids of unequal complete bipartite graphs remain untested; the cographic results do not cover them. At fixed truncation rank, an exact bounded-degree calculation can test arbitrarily unequal part sizes rather than just a finite grid.",
  "hypothesis": {
    "idea": "The rank-r truncation of M(K_{a,b}) may lose real-rootedness when one part is small and the other grows. Test all feasible part sizes rank by rank, starting at r=5.",
    "why": "Every proper flag ends at a connected partition of rank at most r−1. Each nonsingleton block meets both parts, so a block of size s uses at most s−1 vertices from either part. Thus at most r−1 vertices from each part participate in the entire flag. Choosing those vertices shows that every flag count, and hence every gamma coefficient, has degree at most r−1 separately in a and b.",
    "compute": "Compute flag counts by contracting connected partitions. A quotient state (i,j,k) has i left singletons, j right singletons and k universal vertices. The transition multiplicity to (u,v,w) is i!j!k! [X^i Y^j Z^k] X^u Y^v C^w/(u!v!w!), where C=(exp(Z)−1)exp(X+Y)+(exp(X)−1)(exp(Y)−1). Use the flag formula to recover Γ. Cover a+b≥r+1 by orthants anchored at (h,r+1−h), 1≤h≤r, up to symmetry. An r-by-r grid per anchor determines the exact shifted binomial expansion. Seek alternating rational separators shared by its nonzero coefficient polynomials to clear a whole orthant. If separation fails, test actual integer parameters by square-free Sturm counts; a failed separator is not a counterexample. Recompute any root-count deficit by direct kernel inversion on the specified truncation."
  }
}
