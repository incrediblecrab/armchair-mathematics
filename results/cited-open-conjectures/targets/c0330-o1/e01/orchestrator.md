{
  "action": "swarm",
  "reason": "A counterexample at the least failing s has no universal vertex: deleting a universal vertex preserves saturation with the target reduced to K_{s-1} ∨ P_k, and lowers the conjectured edge count by exactly n−1. This gives both an exact search reduction and a structural constraint for constructing examples.",
  "hypothesis": {
    "idea": "Search three regimes in parallel: small hosts by exact enumeration; large s with m=n−s fixed via complements; and large m via explicit families with repeated vertex neighborhoods but no universal vertex.",
    "why": "In the complement, beating the conjecture means having more than binom(m,2)−sat(m,P_k) edges, a threshold independent of s. At m=k, containment is particularly simple: the complement must have s isolated vertices whose removal leaves a graph whose complement has a Hamilton path.",
    "compute": "Start the exact search at s=4, k=4,5 and m=k,k+1,k+2, computing sat(m,P_k) independently on these small orders. For every candidate, test whether any s-clique has a P_k in its common neighborhood, then repeat after adding each missing edge. Retain only strict edge-count improvements with a path-and-clique witness for every addition."
  }
}
