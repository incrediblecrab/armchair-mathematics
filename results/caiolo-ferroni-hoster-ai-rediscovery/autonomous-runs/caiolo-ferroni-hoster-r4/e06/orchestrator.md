{
  "action": "deepen",
  "reason": "The K₄ and wheel certificates allow arbitrary pencil sizes but require a private direction for each pencil. Bicircular matroids remove that restriction: doubling one edge saturates its two endpoints, which changes closure along every incident edge. Their flats still admit an exact subset recurrence.",
  "hypothesis": {
    "idea": "Search bicircular matroids of multigraphs formed from chorded cycles and prisms on 9–14 vertices. Give each edge e an independently chosen multiplicity m_e. Start with multiplicities 1 and 2, then increase selected multiplicities to create unequal sizes among overlapping rank-two flats.",
    "why": "Changing one copy to two can change which vertex sets support cyclic components, not just how many flags have a given type. This tests a closure interaction absent from the previous pencil interpolation.",
    "compute": "Write B(U) for the bicircular matroid of the induced multigraph on U. A flat of B(U) consists of all edges induced by W⊆U, where every induced component on W contains a cycle, together with a forest on U∖W. Parallel pairs count as cycles. Thus in B(U) plus k coloops, subflats of type B(W) plus h coloops have multiplicity [y^h](1+y)^k Σ_F y^{|F|}∏_{e∈F}m_e, summing over simple forests on U∖W. Use these counts to compute flag numbers and the exact gamma polynomial. Compare its square-free degree with its negative Sturm count; for any deficit, report the graph and multiplicities and independently certify H* by the signed reversed-characteristic interval recurrence."
  }
}
