{
  "action": "team",
  "reason": "Fixing m=n−s makes the target independent of s: a counterexample needs more than C(m,2)−sat(m,P_k) missing edges. This makes it possible to search across s rather than testing each clique size separately.",
  "hypothesis": {
    "idea": "Search for a complement F that fails the following test but passes it after deletion of any one edge: discard m−k vertices, then fit all remaining edges inside a copy of the complement of P_k on k vertices.",
    "why": "The discarded vertices are exactly those outside the proposed copy of K_s ∨ P_k. The s clique vertices must be isolated in the remaining complement. If F already has s isolates, they can be used as the clique, reducing the problem to ordinary P_k-saturation. Thus a counterexample needs more than m nonisolated vertices in F.",
    "compute": "Run three tracks: enumerate edge-minimal failing complements for k=4,5 and small m≥k; test parameterized complements consisting of a dense core with pendant stars or disjoint cliques; and derive edge bounds from the successful deletion witness for each edge, using k=6, m=10 as the first larger-path case. For any candidate above the target, certify sat(m,P_k) exactly, rule out every discard set for F, and exhibit a successful discard set and path ordering after each edge deletion up to symmetry."
  }
}
