{
  "action": "deepen",
  "reason": "The fixed rim coloring settles independent hubs, but not adjacent hubs: each may extend individually while competing for the same colors. Splitting one hub into two adjacent hubs tests this coupling while keeping the rim small enough for an exact calculation.",
  "hypothesis": {
    "idea": "At k=5, split a 13-rim into arcs of six and seven edges. Place adjacent hubs u,v inside, one per arc, both attached to the shared endpoints. On each arc use the complementary spoke lengths from an independently chosen admissible profile. Glue a second such cap outside the rim with a rotation or reflection.",
    "why": "The edge uv requires disjoint hub sets. On the fixed (66:30) palette, the two hubs together can use at most five copies of each maximum rim mask and one spare. This gives a cheap joint test that the one-hub search did not impose.",
    "compute": "Deduplicate restricted profiles, reject caps of odd girth below 13, and test the fixed palette jointly. Skip pairs where both caps extend it. For each remaining pair, test target feasibility exactly: per cap assign nonnegative rational masses to (independent rim mask, hub state neither/u/v), with total 11, vertex marginals 5, and the spoke overlap bounds. Equate the two caps’ masses for each rim mask after twisting. If infeasible, verify simplicity, planarity and full odd girth on the expanded graph, then extract integer vertex weights W and certify the exact maximum independent-set weight A with 5W>11A."
  }
}
