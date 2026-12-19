{
  "action": "deepen",
  "reason": "The evidence favors the fractional conjecture. A three-edge cut offers more leverage than another order cutoff: one exact test on each side can certify every pairing of passing patches, including unequal ones.",
  "hypothesis": {
    "idea": "For a patch with three pairwise nonadjacent cofacial ports of degree at most two, test whether an exact 3/8-marginal law can leave all ports empty with probability at least 3/8 while selecting at least two ports with probability at most 1/2.",
    "why": "The empty-mask bound comes from adding one vertex adjacent to all three ports: whenever it is selected, all ports are empty. For two laws satisfying that bound, the only remaining disjoint-mask coupling condition is that their probabilities of selecting at least two ports sum to at most one. Indeed, if an increasing mask family contains a singleton {i}, every mask blocking that family must contain i, so the two probabilities sum to at most 5/8 + 3/8. Up to exchanging sides, the only nontrivial family left is the self-dual family of masks of size at least two.",
    "compute": "Reuse the three-port patch census. By exact LP, minimize the probability of selecting at least two ports subject to the vertex marginals and empty-mask bound. If the LP is infeasible, test the patch with the added vertex. If the optimum exceeds 1/2, join two reflected copies at corresponding ports and test the unrestricted graph. Neither a failed patch test nor a failed coupling is a counterexample: require explicit integer weights of total W and an independently computed maximum independent-set weight A with 8A < 3W."
  }
}
