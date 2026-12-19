{
  "action": "swarm",
  "reason": "A counterexample requires a nonintegral hive polytope. An integral polytope with exactly three lattice points is either a segment of lattice length two or a unimodular triangle in its affine lattice. Their dilation counts are exactly the two proposed formulas.",
  "hypothesis": {
    "idea": "Look for a hive polytope with exactly three integral hives but affine dimension at least three. Its dilation count would eventually exceed both formulas. Also test nonintegral polygons, where a discrepancy could appear already at M=2.",
    "why": "The three integral hives need not span the rational polytope. Compute dimension from the full hive inequalities, not from the three enumerated points. A fractional vertex is a search lead, not a certificate.",
    "compute": "In parallel, enumerate small partition triples by increasing rank and width, search near Horn equalities for thin higher-dimensional polytopes, and test boundaries of known fractional hives. Retain triples with LR count exactly 3. Test M=2 first (allowed counts 5 and 6), then M=3 (7 and 10). Prioritize dimension-at-least-three survivors for larger M. Certify any mismatch with explicit partitions, M, and reproducible exact LR-tableau counts at both scales."
  }
}
