{
  "action": "deepen",
  "reason": "The thread-shortening result turns a search over unbounded subdivision lengths into a finite search for each core. A whole class of length assignments can also be rejected with one spanning-tree certificate.",
  "hypothesis": {
    "idea": "Search for a counterexample among reduced irregular cores, exhaustively by increasing number of core edges. Include leaves, parallel threads, and threads returning to the same vertex.",
    "why": "Fix which core edges are single edges. Every other thread has the same contribution to Q = n − 2R at either reduced length, because every internal 2–2 edge contributes zero. Subdivision cannot decrease the maximum spanning-tree leaf count: subdivide a tree edge in place, or attach the new vertex as a leaf if the edge is outside the tree. Thus a tree with ℓ − 2 ≥ Q in the shortest realization rules out every longer realization in that class.",
    "compute": "Budget 32 sandbox runs. Generate nonisomorphic connected multigraph cores with no degree-two vertices. For each single-edge mask compatible with simplicity, use length 2 for the other open threads and 3 for returning threads. Apply the leaf filter there; for surviving masks, test every inequivalent choice of lengths 2/3 and 3/4 respectively. Compute radius by BFS from every vertex and compare Q with n − 2rad using certified radical bounds. For a strict failure return the adjacency list, all eccentricities, endpoint-degree counts, and exact inequality; otherwise report the largest fully exhausted core-edge count."
  }
}
