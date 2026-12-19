{
  "action": "deepen",
  "reason": "At p=19 the largest collinear subset of a counterexample must have size 3, 4, or 5. This makes an exhaustive search by plane slices more promising than extending five-point seeds in the full space.",
  "hypothesis": {
    "idea": "Fix a largest line L of size m and enumerate the richest plane through it first. If q planes through L contain points outside L, then 2≤q≤⌊18/m⌋: each contributes at least m directions distinct from L and from the contributions of the other planes.",
    "why": "The richest such plane contains N≥m+⌈(19−m)/q⌉ points. It determines at least m+1 internal directions, while one exterior point gives N distinct external directions, so N+m+1≤19. This rules out m≥7 and forces q=3 for m=6. But then 1+3m=19 exhausts the budget: projection along L could determine only those three quotient directions. The projection contains the origin and a point on each of three distinct rays. Four noncollinear points determine at least four directions in odd characteristic: a triple and an outsider suffice, and without a triple, three directions would force a parallelogram with parallel diagonals. Thus m=6 is impossible too.",
    "compute": "For m=3,4,5 enumerate planar slices A containing the normalized m-point line, with N≥6,8,10 respectively. Put A at z=0 and normalize one exterior point to (0,0,1). If A determines k directions, every further point (u,t), t≠0, requires all normalized external slopes (u−a)/t for a∈A to fit in a common set of size ≤19−k. Branch on exterior points using this union bound and count exterior–exterior directions as well. Report exhaustion counts by (m,N), or certify a survivor by its 19 coordinates, a nonzero frame determinant, and its complete normalized direction set."
  }
}
