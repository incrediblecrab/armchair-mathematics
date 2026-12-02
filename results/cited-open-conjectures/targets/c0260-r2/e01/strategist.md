[
  {
    "idea": "Test the 44-vertex cyclically 4-edge-connected snarks of oddness four for a (1²,2⁴) obstruction.",
    "why": "[9] already answers the (1,2⁷) question affirmatively. For (1²,2⁴), [8,10] leave only connected, non-3-edge-colorable cubic graphs on at most 70 vertices: a noncubic component could be extended beyond 70 by attaching a path at a deficient vertex, then colored by restriction. Oddness four gives a specific obstruction to test: every 2-factor contains at least four odd cycles, and each must contribute an edge to an induced-matching color.",
    "compute": "Use the published census of these 44-vertex snarks. For each graph, encode exactly one of six colors per edge. For the first two colors, forbid equal colors at line-graph distance 1; for the last four, forbid equality at distances 1 and 2. Compute distances in the full graph before assigning colors.",
    "progress_signal": "A verified coloring eliminates one census member. A graph6 string and an independently checked UNSAT proof for its six-color formula would refute the underlying conjecture, not the historical attribution."
  },
  {
    "idea": "Test whether three individually colorable lobes have incompatible color requirements at a common bridge hub.",
    "why": "Each odd lobe forces its bridge into any perfect matching, but the three bridges meet at one vertex. A subdivided K₃,₃ lobe adds a second constraint: its ten internal edges pairwise conflict for induced colors, so exactly six must use the two ordinary colors. Neither condition alone rules out a coloring; the test is whether the boundary requirements can coexist.",
    "compute": "Use K₄, K₃,₃, Petersen, and the two 22-vertex Loupekine snarks as bases. Subdivide one edge from each edge orbit at p and add a pendant edge px. Tabulate the feasible colors of the three edges at p by exact SAT; up to permutations within each palette there are only seven patterns. Choose three lobes with repetition and identify their pendant vertices x. Restore color permutations and check all cross-lobe conflicts. The largest assembly has exactly 70 vertices.",
    "progress_signal": "An empty compatibility table identifies a specific triple of rooted lobes. Confirm it with a checked UNSAT proof on the assembled graph, without fixing any boundary colors."
  },
  {
    "idea": "Test whether neighboring triangles in a bridgeless Petersen expansion force a fifth induced-matching color.",
    "why": "Two matchings cannot cover a triangle. Thus each expanded vertex forces a local choice of strong edge, and a link between triangles can make two such choices conflict at distance two. These graphs remain outside the class-I theorem: in a proper 3-edge-coloring the three edges leaving each triangle would have distinct colors, so contracting the triangles would 3-edge-color Petersen.",
    "compute": "For each nonempty subset of Petersen vertices, replace every selected vertex by a triangle, attaching one former edge incidence to each triangle vertex. There are only 1,023 subsets before quotienting by automorphisms, and at most 30 vertices per graph. Run the six-color formula on one representative per orbit; allow more than one strong edge per triangle.",
    "progress_signal": "Failure when exactly one strong edge is imposed per triangle is not a counterexample. Require a checked UNSAT proof for the unrestricted formula; if every orbit yields a verified coloring, the entire expansion family is excluded."
  }
]
