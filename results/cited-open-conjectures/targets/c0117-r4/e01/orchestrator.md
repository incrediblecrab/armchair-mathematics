{
  "action": "team",
  "reason": "Start with an exact search over all degrees and index pairs, while independently testing both tails beyond the exhaustive range. Include nonadjacent pairs: checking only m=n does not test strong q-log-convexity.",
  "hypothesis": {
    "idea": "A negative coefficient may occur for unequal indices or near a degree boundary where the two products nearly cancel.",
    "why": "For m≥2, the coefficients at degrees 2 and m+n cancel exactly: each size has just one decreasing and one increasing permutation. The first nontrivial comparisons are one degree inward.",
    "compute": "First, use Robinson–Schensted and the hook-length formula to compute P[r,k]=Σ(f^λ)^2 over partitions λ of r with λ₁=k, then scan every coefficient of P[m−1]P[n+1]−P[m]P[n] for 1≤m≤n≤40, with P[0]=1. Second, extend degrees d≤8 to larger indices by enumerating only shapes of width ≤d. Third, extend degrees d=m+n−j for j≤8 by enumerating only shapes with at most j boxes below the first row. For any negative entry, retain (m,n,d) and both exact convolution sums for independent verification."
  }
}
