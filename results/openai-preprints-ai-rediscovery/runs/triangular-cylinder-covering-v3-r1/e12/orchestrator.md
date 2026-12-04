{
  "action": "deepen",
  "direction": "notP",
  "reason": "Three extra directions are the first tetrahedral case not ruled out by the half-plane certificate. A finite search can preserve the known equality cover exactly and certify any strict saving without rounding a fractional cover.",
  "hypothesis": {
    "idea": "Keep the opposite-edge axes u,v and add three axes c+pᵢu+qᵢv. Start with slopes (1/2+η,1/2−η), (−1/2,−1/2), (−1/2,1/2) for positive rational η, then vary all three independently.",
    "why": "At η=0 all five axes are edge directions. For η>0 the slope triangle strictly contains zero: the first slope moves across the diagonal through the second, away from the third. This crosses the half-plane obstruction while retaining the exact half-cost cover as a benchmark. Screen the other two matchings before optimizing.",
    "compute": "Partition the regular tetrahedron into t-slabs with a breakpoint at 1/2. Within each slab, split the x- and y-intervals at fixed fractions of their moving widths, giving polyhedral cells. For each axis, overlay the projected cell polygons and price each planar atom once. Use a binary optimization: assign every cell to one axis and purchase every atom in its footprint. The unswitched matching costs exactly A_min/2 on every refinement. Refine near cells that switch axes; certify any strict deficit by exact polygon-union areas and A_min=3V/D. A nonnegative optimum excludes only that mesh and menu."
  }
}
