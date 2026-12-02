[
  {
    "idea": "Look for a rooted graph whose attachment vertex cannot use either 1-colour. Three copies would turn that local obstruction into a counterexample.",
    "why": "Join the three roots to one new hub. They are pairwise at distance two, so at most one can use colour 2 and at most one can use colour 3. Conversely, if the root can use a 1-colour, copy that colouring three times and give the hub the other 1-colour: high-colour vertices in different copies are then at distance at least four.",
    "compute": "Subdivide one edge of each connected simple cubic graph on at most 14 vertices, and of both 18-vertex Blanuša snarks. Use the subdivision vertex as root and test one edge per automorphism orbit. Solve the exact packing constraints with the root pinned to the first 1-colour; swapping the two 1-colours covers the other case.",
    "progress_signal": "A single proof-checked UNSAT instance suffices. Output the base edge list, the subdivided edge and the pinned UNSAT proof. The three-copy graph is cubic and has a bridge, so it is not Petersen. A SAT witness rules out that entire three-copy candidate."
  },
  {
    "idea": "Test connected cyclic two- and three-sheeted covers of Petersen, prioritising covers that preserve the most pentagons.",
    "why": "A base pentagon with zero net shift lifts to a pentagon on each sheet. Every one must contain a high colour. Such covers preserve many of Petersen's odd-cycle constraints, but increased distances can permit new colourings, so noncolourability must be tested on the cover itself.",
    "compute": "Fix a spanning tree of Petersen and orient its six non-tree edges. Give tree edges shift zero and enumerate every nonzero vector of six shifts modulo p, for p = 2, 3. A shift s on uv joins (u,i) to (v,i+s). This gives 63 and 728 connected candidates before isomorphism reduction. Compute distances in each cover and encode exactly one colour per vertex, forbidding equal-colour pairs at distances at most 1, 1, 2 and 3 respectively.",
    "progress_signal": "A checked UNSAT proof together with the oriented base, p and shift vector certifies an explicit counterexample of order 20 or 30. As controls, the same encoding should reject Petersen and accept its bipartite double cover."
  },
  {
    "idea": "Search dense arrangements of triangle and pentagon cells, where hitting every cell with a high colour may still leave an odd cycle running through several cells.",
    "why": "Each odd cell needs a 2- or 3-colour representative. Links between cells constrain those representatives and introduce additional cycles. Unlike a full triangle expansion, a pentagon cell has induced claws, so the claw-free theorem does not settle these graphs.",
    "compute": "Delete the edges of a k-cycle from K6 for k = 3, 4, 5. Replace each vertex by a cycle of its remaining degree, with one port per incident edge, and link corresponding ports. The k triangles have unique port orders; each of the 6-k pentagons has 12 up to dihedral symmetry, giving only 1,884 labelled cases in total. Enumerate each 3-packing B. Starting with A empty, find an odd cycle in G minus (A union B) and branch on adding each of its vertices at distance greater than two from A in the original G.",
    "progress_signal": "A bipartite residual gives a colouring immediately. A counterexample certificate consists of the port orders and an exhaustive branch tree in which every leaf exhibits an odd cycle with no eligible vertex. This checks cross-cell odd cycles, not just whether the individual cells were hit."
  }
]
