[
  {
    "idea": "At (a,b)=(4,9), repair a coloring of K_25 that misses being a counterexample by exactly one blue cycle.",
    "why": "Color ij red iff j−i≤2 for i<j. Neither red path orientation occurs: its outer edge would span at least three positions. A blue monotone 9-cycle needs eight successive gaps of at least three. Since the total span is at most 24, its vertices must be 0,3,6,…,24. This identifies the exact obstruction before any search.",
    "compute": "For w=5, then 7 and 9, let B be the first w and last w vertices. Free all edges with both endpoints in B, including edges between the two ends; keep every other color fixed. Substitute the fixed colors into the paper's clauses for both red orientations on four-subsets and the blue perimeter on nine-subsets. Solve each resulting SAT instance with a 300-second cap.",
    "progress_signal": "A model gives a counterexample at the predicted threshold 25: publish its edge mask and independently count zero copies in each red orientation and zero blue cycles. UNSAT at width w excludes every smaller boundary repair as well, but not interior changes."
  },
  {
    "idea": "At (14,3), test orders of a fourfold blow-up of the eight-vertex Möbius ladder on K_32.",
    "why": "Use four vertices per label in Z/8, with blue edges exactly when labels differ by 1, −1 or 4 modulo 8. This gives no blue triangle, blue degree 12, and 192 blue edges. It clears both necessary tests from the log: degree at most 13 and at least binom(32−14+2,2)=190 blue edges. Only the vertex order remains to be chosen.",
    "compute": "Enumerate label permutations π up to rotations and reflections of the labels. Test four consecutive copies of each label in π order, then two passes with two copies per label per pass, the second pass following any cyclic shift of π or its reversal. This gives at most 42,840 words. For each, compute the longest red alternating path by interval DP: start each red edge in both directions and alternately move one endpoint strictly inward along a red edge.",
    "progress_signal": "Record the exact minimum longest-path order and a minimizing word. A value at most 13 makes that word and the modular color rule a certificate on K_32; a value at least 14 eliminates precisely the tested orders, not the underlying graph in every order."
  },
  {
    "idea": "At (7,4), turn a full-size clique-avoiding witness into a cycle-avoiding witness by recoloring a constrained set of edges.",
    "why": "Table 10's lower bound of 22 supplies a K_21 coloring with neither red path orientation nor a blue K_4. Here 21 is already the conjectured cycle threshold. Unlike vertex insertion, no new vertex needs protecting: the initial obstructions are exactly the blue monotone four-cycles, each of which already has a red diagonal.",
    "compute": "Take the supplementary (7,4) clique witness in its published order. First permit only blue-to-red flips: hit the perimeter of every existing blue monotone four-cycle while forbidding both red path orientations. Then allow at most one, then two, originally red edges to turn blue, restoring the cycle clause on every quadruple so newly created cycles are checked. The full instance has 210 edge variables, 5,985 quadruples and 116,280 seven-subsets.",
    "progress_signal": "Report the smallest tested red-to-blue budget admitting a model, its flip list, and independent zero counts for both red orientations and the blue cycle. If all three budgets are UNSAT, any repair of this seed in this order must turn at least three originally red edges blue, regardless of how many blue edges are turned red."
  }
]
