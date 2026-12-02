{
  "action": "deepen",
  "reason": "Nonrecursive triangular patches have a concrete behavior the split-patch tests miss. In an octahedron, center the face opposite the outer triangle. Its three corners must have distinct colors, and each outer corner sees only two of them, so no fourth color reaches all three outer corners. This rules out a centered-triangle table row, not a valid coloring.",
  "hypothesis": {
    "idea": "Search for a triangular patch in which fixing the outer colors to 0,1,2 makes the internal demands impossible. Adding one exterior vertex adjacent to all three corners would turn that patch into a counterexample.",
    "why": "The cap test is exact: its degree forces the outer triangle to be rainbow. Conversely, any rainbow assignment satisfying the internal demands extends by giving the cap the fourth color, which satisfies all three corners. There is also a useful positive certificate: a rainbow witness satisfying the corners without a cap can replace a face center under arbitrary further gluing, without reproducing its exact seen sets.",
    "compute": "For each inequivalent outer face of every 4-connected sphere triangulation through order 12, fix its colors to 0,1,2 and test every bounded-face centering mask using the interval certificate. First enforce all demands; passing masks certify substitution at arbitrary depth. For each failed mask, exhaust again with only the three corner demands omitted. If that count is zero, output the capped graph and independently certify zero from its open neighborhoods. Otherwise retain the full corner seen sets for gluing; the failed first test alone is not an obstruction."
  }
}
