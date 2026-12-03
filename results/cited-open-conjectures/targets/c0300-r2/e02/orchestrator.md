{
  "action": "deepen",
  "reason": "The five tight patches each attain demand 3/8 alone. Joining two preserves the upper bound of 12 on independent-set size, so there is no slack: a feasible distribution must use compatible pairs of maximum sets and cover every vertex with probability exactly 3/8.",
  "hypothesis": {
    "idea": "A planar matching between degree-two vertices of two tight 16-vertex patches may prevent their maximum-set distributions from being coupled.",
    "why": "One matching edge always permits a coupling: its endpoints each have marginal 3/8 and can be scheduled disjointly. Two or more edges impose simultaneous constraints that the individual marginals do not settle.",
    "compute": "For every pair of listed patches, including two copies of the same patch, enumerate matchings of size at least two between degree-two vertices and retain planar joins up to isomorphism. Test exact 3/8 marginals by rational LP on compatible pairs of six-vertex independent sets. For an infeasible join, output the two graph6 strings, matching edges, and nonnegative integer weights w. Verify 8α_w < 3w(V) exactly by tabulating each patch's maximum independent weight for every occupied-port mask and maximizing the sum over compatible masks. If all joins pass, report the number of classes and retain their rational couplings."
  }
}
