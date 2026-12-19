{
  "action": "deepen",
  "reason": "The reported evidence favors the fractional bound, but the nine-set obstruction at order 32 remains untested. Choosing a maximum independent set of the nine-set, rather than an arbitrary independent four-set, puts all nine marked vertices on one side of the search.",
  "hypothesis": {
    "idea": "A tight 32-vertex graph has a nine-set S meeting every maximum independent set in at most three vertices.",
    "why": "Let Q be a maximum independent set of G[S], with k = |Q| ≥ 4 by R(3,4) = 9. Maximality gives S ⊆ N[Q]. For H = G − N[Q], any independent set of size 12−k would extend Q to a maximum set hitting S at least four times. Thus α(H) ≤ 11−k and max(0,32−4k) ≤ |V(H)| ≤ floor(8(11−k)/3). For k = 4 the core has only 16–18 vertices, and all five other marks must be neighbors of Q.",
    "compute": "Enumerate eligible nine-vertex induced graphs G[S] and maximum choices Q up to symmetry. Start with k = 4, then increase k. Complete N[Q] and attach cores within the derived bounds, allowing disconnected cores and enforcing simplicity, planarity and maximum degree three. Retain only triangle-free completions with α(G) = 12. For each survivor compute M = max_I (6|I| + |I∩S|) exactly. Report an edge list, S and the exact M only if 8M < 603: the total weight is 201, and the proposed obstruction forces M ≤ 75. This would refute the fractional extension, not the independence theorem or the historical attribution."
  }
}
