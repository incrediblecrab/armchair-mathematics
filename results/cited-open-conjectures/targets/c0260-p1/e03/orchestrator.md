{
  "action": "extremes",
  "reason": "Test the unresolved (1²,2⁴) conjecture on a family with unbounded oddness. Unlike the certified dot products, this construction places two fragment ports at the same vertex, so the all-ordinary-0 gluing pattern cannot work.",
  "hypothesis": {
    "idea": "For n ≥ 3, build two rings indexed modulo n. In each ring take vertices v_i and blocks B_i, each a Petersen graph with adjacent vertices 0,1 deleted, with ports (a,b,c,d)=(4,5,2,6) in the log's labeling. Add v_i a_i, c_i v_{i+1}, and d_i b_{i+1}. Join corresponding v_i vertices of the two rings by rungs. Test this explicit cubic family for a cyclic incompatibility among packing colors.",
    "why": "In an ordinary proper three-edge-coloring of a block with stubs, parity forces the two stub colors at a,b to agree: if they differed, the pair at c,d would use the same two colors, allowing the deleted vertices and edge to be restored and three-edge-coloring Petersen. Likewise c,d agree. Thus the join d_i b_{i+1} forces equal colors on two edges at v_{i+1}. Disjoint consecutive block pairs give arbitrarily many such obstructions. This motivates the packing test but does not settle it.",
    "compute": "Run unrestricted packing SAT for n=3 through 12. For any UNSAT result, emit the edge list and a checkable refutation using conflicts computed directly in the line graph. If all are SAT, test whether the witnesses extend to every n: seek repeatable strips of lengths 2 and 3 with identical boundary records, retaining each joining-edge color and the incident strong colors at its endpoints. Verify every seam against the full induced-matching rule. Compatible strips would certify every n ≥ 3; failure to find them is not a counterexample."
  }
}
