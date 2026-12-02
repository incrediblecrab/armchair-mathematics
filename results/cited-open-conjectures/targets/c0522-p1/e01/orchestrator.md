{
  "action": "team",
  "reason": "At ν = 4k, a k-matching covers exactly half the vertices. Extendability therefore means that a half has a perfect matching if and only if its complement does. This gives both an exact search test and a way to construct candidates without assuming the stronger property that every half has a perfect matching.",
  "hypothesis": {
    "idea": "Target the high-degree branch at ν = 4k, starting with (k, ν) = (3, 12).",
    "why": "For (3, 12), δ ≥ 8 violates the conjecture and is equivalent to the complement having maximum degree at most 3. That branch can be searched exhaustively up to isomorphism.",
    "compute": "1. Enumerate unlabeled subcubic complements on 12 vertices and test their connected complements exactly. 2. Run an independent SAT search at (3,12), including the other forbidden degree δ = 5, then target (4,16). 3. Test structured candidates formed by joining two 2k-vertex halves, each consisting of two disjoint odd cliques, and search their extendability-preserving edge deletions. For any hit, certify extendability by checking every half and exhibiting a k-matching. For each edge e, give a k-matching on a half S disjoint from the endpoints of e and a Tutte obstruction to a perfect matching on the complementary half after deleting e."
  }
}
