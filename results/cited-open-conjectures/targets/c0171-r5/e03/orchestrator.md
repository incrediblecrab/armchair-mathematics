{
  "action": "synth",
  "reason": "The unbounded segment-length search has an exact parity reduction. Subdivide an edge twice in a graph of radius r. Take a BFS tree rooted at a center. If the edge is in the tree, subdivide it there; otherwise attach one new vertex as a leaf at each endpoint. Either spanning tree has diameter at most 2r+2, so the new radius is at most r+1. If either endpoint had degree 2, the edge sum increases by exactly 1. Thus stretching an already-subdivided segment by two cannot decrease R−rad.",
  "hypothesis": {
    "idea": "Any counterexample has a counterexample on the same core with every nonloop segment of length 1, 2, or 3 and every returning segment of length 3 or 4. Shortening to these lengths preserves simplicity and cannot destroy a strict violation.",
    "why": "There is also an all-ranks subcubic exclusion. Let h count degree-3 vertices, t count leaves, and L be the maximum spanning-tree leaf count. A maximal distance-at-least-3 packing of degree-3 vertices covers them by radius-2 balls of size at most 10. Its disjoint stars extend to a spanning tree, so h≤10(L−2). Also t≤L≤3(L−2) for a branched graph. The log’s edge bound gives F≤ah+bt with a=5/2−√6 and b=1/2−(2−√2)/√3. Since 10a+3b<1, F<L−2.",
    "compute": "Enumerate parity-reduced profiles up to core automorphism, retaining only Δ≥4. Rank 5 is already impossible: its necessary inequality (Δ+8)α+Δβ<6 fails at Δ=4 and its left side increases thereafter. Start at rank 6, prune by spanning-tree leaves, and compute all eccentricities on each surviving expanded graph, including segment interiors. For any hit, return the edge list, degree-product counts, and exact radius certificate."
  }
}
