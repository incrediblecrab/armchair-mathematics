[
  {
    "idea": "Test whether three odd lobes impose incompatible requirements on their bridges. Form each lobe by subdividing one edge of K4, K3,3, the triangular prism, or the Petersen graph. Join the three subdivision vertices to one new vertex.",
    "why": "A graph could refute the conjecture, not its historical attribution. The (1,2^7) question already has a positive answer by [9]. For (1^2,2^4), neither ordinary matching can be perfect here: it would need all three bridges. The subdivided K3,3 lobe is especially restrictive because it needs all four induced-matching colors internally.",
    "compute": "There are five rooted lobe types up to symmetry and 35 unordered triples. For each lobe with its bridge attached, enumerate the feasible triples of colors on the bridge and the two internal edges at the subdivision vertex. Three records are compatible exactly when the bridge colors are distinct and each strong bridge color is absent from the other two lobes' recorded internal edges.",
    "progress_signal": "An empty compatibility table identifies a specific graph. Certify it by publishing its edge list and a checked UNSAT proof for the unrestricted CNF: exactly one color per edge, forbidding equal ordinary colors at line-graph distance 1 and equal strong colors at distances 1 or 2. A compatible record for every triple eliminates all 35 candidates."
  },
  {
    "idea": "Test whether dense blocks at several Petersen vertices exhaust the same four strong colors. Replace each vertex in a nonempty subset S by K2,3, attaching its three former neighbors at distinct degree-two vertices.",
    "why": "The six internal edges of a block pairwise conflict for strong colors. Two ordinary matchings cover at most four of them, so at least two strong colors occur internally. Every edge leaving the block sees all six internal edges. An edge joining two blocks must therefore avoid both sets of internal strong colors.",
    "compute": "Represent Petersen vertices as the two-element subsets of {1,2,3,4,5}, adjacent when disjoint. Test one S per orbit under permutations of the five labels; port order does not matter by symmetry of K2,3. Solve the unrestricted CNF on each resulting graph, of order 10+4|S| at most 50.",
    "progress_signal": "An orbit representative S and a checked UNSAT proof certify a counterexample without assuming how many strong colors any block uses. A verified coloring for each orbit rules out every placement."
  },
  {
    "idea": "Test global odd-cycle constraints on the published 44-vertex snarks of oddness four from Goedgebeur, Máčajová, and Škoviera.",
    "why": "The cited results favor the conjecture: only class II cubic components on at most 70 vertices remain. Indeed, a connected noncubic candidate could be extended past 70 by attaching a path at a deficient vertex, then colored by restriction using [10]. Oddness four targets a remaining difficulty: every spanning 2-factor has at least four odd cycles, each of which needs an edge outside the two ordinary colors.",
    "compute": "For each catalogued graph, choose a perfect matching P. Try up to 64 ways to select one edge from each odd cycle of G−P. Let R be P together with the selected edges. Test whether L(G)^2 restricted to R is 4-colorable; the remaining paths and even cycles can alternate the ordinary colors. Send every unresolved graph to the unrestricted six-color CNF.",
    "progress_signal": "A successful residual coloring gives an explicit positive witness. Failure for a fixed P or even for every tested 2-factor is not a counterexample; only the graph's edge list and a checked unrestricted UNSAT proof count."
  }
]
