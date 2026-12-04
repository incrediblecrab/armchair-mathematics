{
  "action": "swarm",
  "reason": "Two disjoint copies of \(K_k\) give exact equality before connectivity is imposed. This supplies a tight starting point for a structured search, while an independent small-graph search can test whether a different mechanism is more promising.",
  "hypothesis": {
    "idea": "Join two equal or nearly equal cliques through selected vertex subsets. Concentrating the new edges on a few vertices may lower R while letting a second eigenvector retain opposite signs on the two cores.",
    "why": "The exact identity n/2 - R = (1/2) sum_{uv in E}(1/sqrt(d_u) - 1/sqrt(d_v))^2 isolates the tradeoff: a violation requires this degree-imbalance deficit to exceed n/2 - 1 - lambda_2.",
    "compute": "Sweep clique sizes and connector subset sizes, testing complete bipartite joins between the selected subsets and shared hubs. In parallel, screen small connected graphs without structural restrictions. Certify a hit by giving the graph, computing R from edge counts by degree pair, and proving that A has at least two eigenvalues strictly above R - 1 by exact inertia; for an equitable construction, two such eigenvalues in the symmetric quotient suffice."
  }
}
