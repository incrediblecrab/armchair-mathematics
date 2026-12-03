{
  "action": "deepen",
  "reason": "Test subdivisions of the icosahedron in which all 20 facial triangles become shortest odd cycles. This couples constraints across a 5-connected core rather than across the triangular seams already tested. The planar dual makes it possible to enforce global odd girth exactly before solving any coloring LP.",
  "hypothesis": {
    "idea": "A nonuniform subdivision of the icosahedron with every face of length g = 2k+3 may have fractional chromatic number above (2k+1)/k. Search k=2 first, then k=3.",
    "why": "Every core edge participates in two tight faces. Writing its path length on the corresponding edge of the dual dodecahedron D makes the lengths incident to each dual vertex sum to g. A dual cut then has odd total length exactly when its vertex side has odd cardinality. Thus requiring length at least g on every odd-cardinality cut rules out short nonfacial odd cycles as well.",
    "compute": "Enumerate positive integer dual edge lengths L with incident sums g, modulo automorphisms of D. Reject any assignment with an odd-cardinality cut of length below g; only cuts with fewer than g underlying edges need checking. For each survivor set q=2k+1 and use a rational LP with one nonnegative mass x_S per subset of the 12 primal terminals, total mass q, and mass k at each terminal. Let d_uv be the mass of subsets containing exactly one of u,v. Require d_uv ≤ L on even paths and d_uv ≥ q−L on odd paths. These are exact path-extension conditions after denominator clearing. For any infeasible instance, output its labeled lengths and extract integer vertex weights on the actual subdivision. Certify α_w by conditioning on all 4096 terminal subsets and optimizing each private path exactly; report a counterexample only if k·w(V) > q·α_w."
  }
}
