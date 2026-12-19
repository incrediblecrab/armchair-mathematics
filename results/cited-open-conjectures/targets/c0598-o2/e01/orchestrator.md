{
  "action": "extremes",
  "reason": "If L is the maximum induced-path order of G, the hardest admissible k for G is max(5, L+1). Start with the smallest k not already settled in the literature and search for graphs that retain cop number at least k−2 as their induced paths are shortened.",
  "hypothesis": {
    "idea": "A small edge edit of a known high-cop graph may eliminate every induced P_k without giving k−3 cops a winning strategy. Use the Petersen graph for k=5 and the Robertson graph for k=6 as seeds if those cases remain open.",
    "why": "Each seed already meets the required cop-number lower bound. On a fixed vertex set, any successful edit must change at least one adjacency within each witnessed induced P_k, giving a focused search rather than random mutation.",
    "compute": "Search by increasing edit budget. For each witnessed induced P_k, branch on deleting a path edge or adding a chord, then look for a fresh witness. For each connected P_k-free candidate, run the exact game attractor for k−3 cops with passing allowed. Return a candidate only with its adjacency list, an exhaustive induced-path check, and a robber invariant covering every initial cop placement and closed under every cop move followed by some safe robber reply."
  }
}
