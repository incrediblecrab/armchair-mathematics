{
  "action": "deepen",
  "reason": "The evidence favors the bound. One sharp test remains: expose three ports by deleting edges without raising the independence number, rather than by subdividing edges. The resulting patch stays tight, so only its maximum independent sets can occur in an 8/3-coloring.",
  "hypothesis": {
    "idea": "A tight spanning subgraph H of the L=12 or L=16 ring may have three pairwise nonadjacent, cofacial vertices T of degree at most two that cannot all be absent with probability 3/8. Adding one vertex adjacent to T would then refute the fractional conjecture.",
    "why": "Since α(H)=3|V(H)|/8, summing the required marginals forces every vertex marginal to equal 3/8 and every sampled set to be maximum. The new vertex can receive marginal 3/8 if and only if some such distribution avoids T with probability at least 3/8. One maximum set avoiding T is not enough.",
    "compute": "Enumerate edge deletions in the two rings up to symmetry, pruning a branch as soon as α rises. For each eligible triple T, maximize Pr(I∩T=∅) by exact LP over maximum independent sets with all marginals 3/8. If the optimum is below 3/8, retain the augmented edge list, verify planarity, triangle-freeness and maximum degree three, and extract nonnegative integer weights w for which an independent MWIS computation confirms 8α_w<3w(V)."
  }
}
