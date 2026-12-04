{
  "action": "extremes",
  "reason": "At equality in the independence bound, a fractional coloring with q = 8/3 has no slack: on any eight-vertex subgraph with independence number three, it must select exactly three vertices almost surely and give each vertex marginal exactly 3/8. This makes tight subgraphs a promising place to test the fractional extension.",
  "hypothesis": {
    "idea": "Start with an 8-cycle labeled 0 through 7 in cyclic order, with added chords 04 and 15. Test whether linking copies through their degree-two vertices can make the required marginals incompatible.",
    "why": "The block is planar (draw the chords on opposite sides) and triangle-free. The only independent sets of size four on the cycle are its two parity classes, and each is hit by a chord. The independent set {0,2,5} certifies that the block has independence number exactly three.",
    "compute": "Test one block, then two disjoint copies with every nonempty matching of added edges between their degree-two vertices, retaining planar graphs up to isomorphism. Use exact rational feasibility on independent sets selecting three vertices per block, with every marginal equal to 3/8. For any infeasible graph, extract nonnegative integer vertex weights w and certify the strict inequality 8 max_I w(I) < 3 w(V) by enumerating all independent sets, not just those selecting three per block."
  }
}
