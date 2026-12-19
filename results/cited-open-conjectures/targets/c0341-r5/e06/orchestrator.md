{
  "action": "deepen",
  "reason": "A perfect-matching reduction makes the search finite across all k on each fixed facial core. This gives a cheaper way to test larger k than moving directly to ten faces at k=3.",
  "hypothesis": {
    "idea": "Search for a counterexample among length assignments from which no doubled dual perfect matching can be removed. Exhaust the four- and six-face cores first, then target eight faces at k=4.",
    "why": "Let g=2k+3 and L be the dual edge-length vector. Since every weighted degree is g and every odd cut has weight at least g, L/g lies in the perfect-matching polytope. If L−2M is admissible at g−2 for a perfect matching M, any fractional coloring at the smaller target lifts: the odd-length edges symmetric-differenced with M form a primal cut, since they have even degree at every dual vertex. Give the two shores complementary new colors, one unit per branch vertex. The endpoint path constraint then needs two extra length units exactly on M, which L supplies.",
    "compute": "For a connected f-face cubic core, the dual has 3f−6 edges and its degree equations have rank at least f−1. Thus L is a sum of at most 2f−4 perfect matchings with nonnegative coefficients totaling g. If g≥4f−8, some coefficient is at least two, so peeling is guaranteed. For six faces it therefore suffices to test odd g≤15. Enumerate in increasing g, discard peelable assignments, and test the rest by exact branch-pattern LP, including zero lengths. For any infeasible case, certify the expanded graph directly by planarity, odd girth, and integer weights with kW>(2k+1)A."
  }
}
