{
  "action": "extremes",
  "reason": "The Lou–Yu connectivity bound and the bipartite minimum-degree theorem point to the nonbipartite regime δ ≥ 2k+2. There the useful parameter is r = ν−2k: deleting a k-matching leaves only r vertices, and the complement has maximum degree at most r−3.",
  "hypothesis": {
    "idea": "Rule out r ≤ 6 by classifying edge-deletion witnesses, then target (k,ν) = (4,16), the first case with r = 8.",
    "why": "For r ≤ 4 every residual graph in this degree range retains a perfect matching after one edge deletion. For r = 6 the complement is subcubic. If the endpoints of a critical edge have no common complement neighbor, a Tutte obstruction after deleting that edge must have empty barrier: a nonempty barrier leaves at least three odd components, and a vertex in a third component is a common complement neighbor. The two remaining components must each have size three, since residual minimum degree was at least two. Thus the complement contains K₃,₃ minus the critical edge, with only its two endpoints able to attach outside. This sharply restricts the six-vertex case.",
    "compute": "Verify the r = 6 diameter and attachment bounds, then run a symmetry-broken search on 16 vertices with complement maximum degree five. Certify any candidate by exact matching DP: write P(S) for the number of perfect matchings of G[S]. Require connectivity, a perfect matching, and P(V∖R)>0 ⇒ P(R)>0 for every eight-set R. For each edge e, output one R containing both endpoints with P(V∖R)>0 and no perfect matching in G[R]−e. Return the edge list, minimum degree, and these witnesses."
  }
}
