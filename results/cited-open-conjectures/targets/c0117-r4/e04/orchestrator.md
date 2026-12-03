{
  "action": "deepen",
  "reason": "The stable-quadrant certificate leaves only finitely many short sizes for each deficit through 64. Every remaining pair (d,m) can be decided for all n, even if its first forward-difference test fails.",
  "hypothesis": {
    "idea": "For every 2≤d≤64 and 2≤m<2d, the coefficient at t=m+n−d is nonnegative for all n≥m. Together with the stable quadrant, this would rule out every counterexample within 64 degrees of the top.",
    "why": "For n≥2d, D is a polynomial in n with leading term (2d/d!)n^(2d−1): the short-block deficit-zero split contributes H(n+1,d)−H(n,d), and every other split has degree at most 2d−2. Thus every forward difference through order 2d−1 is eventually positive. A negative forward difference is not a counterexample.",
    "compute": "Cache exact RSK counts H(s,j) through s=256 and j=64. For each unresolved (d,m), check m≤n<2d directly, then form the forward-difference table from the full ordered convolutions at n=2d,…,4d−1. If its first column is nonnegative, the Newton expansion certifies the entire ray. Otherwise advance the table one integer at a time, checking D at every skipped base until the column is nonnegative. If D<0 occurs, independently recompute and report (m,n,t) and both exact product coefficients."
  }
}
