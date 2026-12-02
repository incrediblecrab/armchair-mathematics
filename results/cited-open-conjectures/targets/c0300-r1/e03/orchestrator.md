{
  "action": "deepen",
  "reason": "A bridge can always couple two feasible pieces using only the endpoint marginals. A matching of three or four edges must couple entire port patterns. This gives a test for a weighted obstruction that the earlier path searches do not exclude.",
  "hypothesis": {
    "idea": "Two individually feasible planar patches may have incompatible port distributions when joined by a noncrossing matching.",
    "why": "At marginal 3/8, a sharp patch can force correlations among its ports. The joined graph is feasible exactly when the two patches admit port distributions that can be coupled without ever selecting both ends of a matching edge.",
    "compute": "Enumerate small triangle-free subcubic patches with three or four distinct cofacial ports of degree at most two. Include patches exposed by deleting a cubic vertex or an adjacent cubic pair from sharp examples. Test each noncrossing matching whose joined graph has at least twelve degree-three vertices. Use a rational LP with local independent-set probabilities giving every vertex marginal 3/8 and coupling variables only for compatible port masks; the coupling marginals must equal the local mask probabilities. For any infeasible join, output the edge list, verify the graph class, extract nonnegative integer vertex weights, and independently compute the exact maximum independent-set weight A. Count it only if 8A < 3 sum(w)."
  }
}
