{
  "action": "team",
  "reason": "It suffices to search hosts with no universal vertex. Deleting a universal vertex reduces both n and s by one and preserves saturation: in any witness copy, the universal vertex can replace a clique vertex, swapping positions if it was on the path. Deletion subtracts exactly n−1 edges from both the host and the conjectured bound. Thus a counterexample with minimum s has no universal vertex, since s=3 is settled.",
  "hypothesis": {
    "idea": "Search for a dense complement C with no isolated vertices that is one edge deletion away, at every edge, from admitting a witness.",
    "why": "Write m=n−s. A witness exists exactly when deleting m−k vertices leaves a subgraph of the disjoint union of the complement of P_k and s isolated vertices. At m=k, deleting one edge from an isolate-free C leaves at least n−2>k nonisolated vertices, so this boundary cannot yield a counterexample.",
    "compute": "Test three directions in parallel: (1) exact small-host search for s=4,5 and k=3,4,5 starting at m=k+1; (2) search complements with repeated identical neighborhoods for larger s, including k=6 starting at m=10; (3) derive density bounds using the fact that every edge uv of C has a set of m−2 vertices disjoint from u,v meeting every other edge, since every edge of the target lies in a K_{s+2}. Certify any candidate by computing sat(m,P_k) exactly, checking |E(C)| > binom(m,2)−sat(m,P_k), ruling out a witness in C, and exhibiting one in C−e for each edge orbit."
  }
}
