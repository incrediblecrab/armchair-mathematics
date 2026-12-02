{
  "action": "deepen",
  "reason": "The leaf certificate reportedly settled every tested core without computing a radius. Rather than extend the cutoff by one edge, look for a structural reason it works on arbitrarily large cores.",
  "hypothesis": {
    "idea": "Every connected graph other than a path has a vertex set H with F(H) ≥ Q = n−2R. Define F(H) = |N[H]∖H| − c(G[H]) − c(J_H), where J_H has vertex set N[H] and just the edges incident to H, and c counts components.",
    "why": "In fact max_H F(H) = L−2, where L is the maximum spanning-tree leaf count. For fixed H, maximize Σ_{v∈H}(d_T(v)−2) over spanning trees T: first span each component of G[H], then each component of J_H, then complete the tree. The resulting sum is F(H). Conversely, for fixed T the sum is maximized by taking its vertices of degree at least three, giving exactly its leaf count minus two.",
    "compute": "Start with degree-threshold sets H on shortest thread masks, then combine local witnesses whose closed neighborhoods are disjoint: their F values add exactly. Target cores with several degree scales, where a single threshold may miss contributions to Q. Seek a size-independent bound, not another cutoff. If an exact maximization gives max F < Q, test the surviving lengths for radius; report a counterexample only with the graph, eccentricities, and an exact edge-degree sum strictly below the radius."
  }
}
