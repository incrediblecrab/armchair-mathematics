{
  "action": "deepen",
  "reason": "The tight census leaves a distinct possibility untested: a non-tight graph can satisfy the independence bound with slack but violate the fractional bound for nonuniform weights. Search that gap before extending the tight census to order 32.",
  "hypothesis": {
    "idea": "Search for a smallest non-tight counterexample through order 24 using the unrestricted weighted independent-set LP.",
    "why": "A vertex-minimal counterexample is biconnected and has no path with three consecutive degree-two internal vertices. To see the path reduction, represent endpoint colors by sets A and B of measure 3 in a palette of measure 8. Choose a middle color M of measure 3 meeting each of A and B in measure at least 1. Both A∪M and M∪B then leave measure at least 3 for the intervening colors. Thus any coloring after deleting the three internal vertices extends.",
    "compute": "Enumerate by increasing order from loopless biconnected planar cubic multigraph kernels, allowing parallel edges and replacing each edge by a path of length 1, 2, or 3. Retain simple triangle-free non-tight graphs; pure cycles satisfy the bound directly. For each graph maximize Σ_v w(v) subject to w≥0 and w(I)≤1 for every maximal independent set. For an optimum above 8/3, output the edge list and scaled integer weights, independently compute M=max_I w(I), and verify 8M<3Σ_v w(v). For negative results, verify rational fractional colorings and report the last fully exhausted order."
  }
}
