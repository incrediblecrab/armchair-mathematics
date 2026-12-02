[
  {
    "idea": "Resolve a dense degree-four graph into cubic graphs: start with five independent vertex pairs arranged in a pentagon, with all four edges between consecutive pairs. Split each vertex into two adjacent vertices, assigning two old edges to each.",
    "why": "All 20 old edges are pairwise at line distance at most two before splitting. The hypothesis is that some split preserves enough conflicts to defeat (1²,2⁴); the original distances alone prove nothing. All three searches target this palette only: as quoted, [9] settles (1,2⁷), and [10] leaves only connected graphs on at most 70 vertices.",
    "compute": "Enumerate the 3^10 splits modulo the symmetries of the pentagon and swaps within its pairs. Skip splits whose old edges form only even cycles: alternating those cycles gives a proper three-edge-coloring with the split edges as the third matching. Rank the rest by the number of old edge pairs still at distance at most two, and test the first 64 inequivalent graphs by unrestricted SAT.",
    "progress_signal": "For a negative, retain the ten split choices and a checked LRAT proof for the full graph: exactly one color per edge, equal ordinary colors forbidden at distance one, equal induced colors forbidden at distances one and two. A high conflict count is only a ranking signal."
  },
  {
    "idea": "Test a four-edge cut joining the first Blanuša snark to the Watkins snark. Delete adjacent vertices u,v from the former and two independent edges e,f from the latter. Join the two former neighbors of u to the ends of e and the two former neighbors of v to the ends of f, allowing both assignments and endpoint orders.",
    "why": "This gives a 66-vertex cubic graph. Unlike a single bridge, four joining edges must satisfy both pieces under one common permutation of the colors. Each piece could admit every port color individually while forbidding the ordered tuple required by the other.",
    "compute": "In canonical vertex order, fix the first edge uv and the first edge e. Take one independent f at each attainable line distance from e and test all eight joins. On each piece, replace the four joining edges by pendant edges and enumerate feasible four-color tuples modulo permutations within each color type. Compare the tables under each join; when they intersect, solve the full graph to include distance-two conflicts across the cut.",
    "progress_signal": "Disjoint tuple tables certify an incompatible join; one shared tuple does not certify a coloring. For any apparent obstruction, save the labeled join and independently check an unrestricted full-graph UNSAT proof."
  },
  {
    "idea": "Look for a global obstruction in a published 34-vertex cyclically 5-edge-connected permutation snark: two induced 17-cycles joined by spokes i–π(i). Test its permutation and the 17 variants obtained by swapping π(i) and π(i+1), with indices modulo 17.",
    "why": "This tests the interaction of two cyclic orders rather than a small cut or high oddness. Two spokes conflict for an induced color exactly when their endpoints are consecutive in either order. The question is whether the two odd cycles impose incompatible additional constraints on those same four colors.",
    "compute": "For each permutation, leave one edge out of each cycle and alternate the two ordinary colors on the remaining paths. For each of the 17² choices, test exact four-colorability of the conflict graph on the 17 spokes and two omitted edges, using distances in the full cubic graph. Stop at the first witness. If all 289 choices fail, run unrestricted packing SAT, allowing ordinary colors on spokes.",
    "progress_signal": "One successful 19-edge test gives a full coloring. Failure of all 289 tests eliminates only the alternating-path strategy. A counterexample requires the explicit permutation and a checked unrestricted UNSAT proof; a timeout counts as neither result."
  }
]
