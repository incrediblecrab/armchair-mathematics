{
  "action": "team",
  "reason": "A counterexample must span three dimensions and have even cardinality. Central symmetry is ruled out: choose a normal perpendicular to a point's displacement from the center. The centered projection then contains zero, and all nonzero values occur in opposite pairs.",
  "hypothesis": {
    "idea": "Test three families in parallel: subsets of the 3×3×3 integer grid, unions of threefold rotation orbits at distinct heights, and subsets of tetrahedral lattice shells with symmetry broken by deletions.",
    "why": "For each point-difference direction d, a generic normal perpendicular to d counts the occupied lines parallel to d. That count must be even. All three families have repeated parallel differences that can satisfy this necessary condition.",
    "compute": "For the grid, use one Boolean variable per site and require an even number of occupied projection layers for each normal stratum. For the other families, reject odd occupied-line counts first. Certify any survivor exactly: check |S| off the collision lines, the occupied-line count on each generic collision line, and the number of distinct dot products with d×e for every pair of nonparallel differences. These strata exhaust the projective normal plane."
  }
}
