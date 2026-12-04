{
  "action": "deepen",
  "direction": "P",
  "reason": "The fractional deficit does not rule out a lower bound that uses one-fold coverage. Seven points with at most two on any allowed axis line require four distinct lines, whereas summing their individual coverage inequalities gives only 7/2. This gives a new constraint to test on the first unresolved tetrahedral menus.",
  "hypothesis": {
    "idea": "Use random finite configurations as certificates. For a finite F inside K, let τ(F) be the minimum number of lines parallel to menu axes that cover F. Every cylinder cover satisfies ∑ᵢ #(πᵤᵢ F ∩ Bᵢ) ≥ τ(F), counting distinct projected points. Thus a positive mixture of configurations proves the desired bound if its integrated τ is at least A_min(K)/2 and its projected counting measure is dominated by area for each menu axis.",
    "why": "In coordinates along three independent menu axes, take the seven points 000, 100, 110, 210, 211, 011, 001. Consecutive points, including the last and first, share an axis line. No three are collinear, so four lines are necessary and sufficient even if more axes are allowed. Translations and invertible diagonal scalings preserve this integer gain and the shared projections.",
    "compute": "Start with the regular tetrahedron, an opposite-edge matching, and three surrounding oblique slopes outside the certified boxes. Mix seven-point configurations oriented along triples of menu axes with singleton tests. Optimize weights on rational translation cells lying wholly inside the tetrahedron. For a candidate certificate, check projected densities on the full projected-cell arrangement, merging coincident projections before charging them. Compare against singleton tests on the same cells to isolate any gain from one-fold coverage."
  }
}
