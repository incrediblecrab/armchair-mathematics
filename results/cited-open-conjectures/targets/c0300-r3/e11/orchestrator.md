{
  "action": "deepen",
  "reason": "The four-copy D′ construction attained marginal 11/28, only 1/56 above 3/8. Test whether heterogeneous pieces can erase that margin by forcing incompatible joint port choices. The earlier mixed tests covered selected pieces, not the full small-piece catalogue.",
  "hypothesis": {
    "idea": "Fix D′ with port slots (4,6,6) at one vertex of a tetrahedron. At each other vertex, independently place a connected triangle-free subcubic planar piece of order at most 11 with three cofacial port slots. Join slots along the six tetrahedron edges, allowing repeated ports where degree permits.",
    "why": "At marginals exactly 3/8, each piece constrains the probabilities of its eight port traces. The gluing is feasible exactly when those four trace laws are marginals of one joint law that never selects both ends of a joining edge. Pairwise overlap tests do not decide this.",
    "compute": "Compute the attainable trace polytopes from local independent sets. For each labeled port-repetition pattern, retain inclusion-minimal polytopes: replacing a piece by one with fewer attainable laws can only make coloring harder. Test inequivalent legal assignments by exact LP over at most 3^6 = 729 joint traces (neither endpoint, or one of two endpoints, per edge). For any infeasible gluing, output its edge list, verify planarity, degrees and triangle-freeness, and recover integer weights w with an exact independent-set maximum satisfying 8 max_I w(I) < 3w(V)."
  }
}
