{
  "action": "team",
  "reason": "Root clustering is a misleading search signal: for PG(4,q), the scale-free failure score 4mB/A² tends to 4/9, while failure requires a score above 1. Search for correlated flag counts instead.",
  "hypothesis": {
    "idea": "Test three sources of flag heterogeneity: rank-5 projective restrictions with uneven point densities on intersecting flats; 2-sums of projective geometries of different orders; and rank-7 or rank-8 Dowling restrictions with phase sets varying by coordinate pair.",
    "why": "In rank 5, writing D_i=W_i−m gives the exact identity 4mB−A²=4(mW_{1,3}−W_1W_3)−(D_1−D_3)²−2D_2(D_1+D_3)−D_2². Thus the useful target is positive rank-1/rank-3 flag correlation with balanced marginals, not density alone. The higher-rank search tests a cubic obstruction that this identity cannot detect.",
    "compute": "First, search point additions and deletions in PG(4,2) and PG(4,3), seeded by two planes meeting in a point and by a hyperplane with a sparse complement; rank candidates by exact 4mB/A². Second, test PG(a−1,q₁) ⊕₂ PG(b−1,q₂) for a,b≥3 and a+b−1≤9, using the subset rank r₁(X)+r₂(Y)−1 when both sides span the gluing point, and r₁(X)+r₂(Y) otherwise. Third, retain all phases within coordinate blocks but only phase zero across blocks, and test the resulting cubics. For any hit, retain the matrix or construction parameters, recompute H* by the interval Möbius recurrence, and certify nonreal roots by an exact discriminant or Sturm count."
  }
}
