{
  "action": "deepen",
  "reason": "At (11,3), a counterexample on 25 vertices would refute the conjecture. The degree bound forces two disjoint red ten-cliques with only five vertices left over, so an exhaustive search is possible without assuming symmetry of the vertex order.",
  "hypothesis": {
    "idea": "Search for an ordering of a maximal triangle-free blue graph on 25 vertices whose red complement avoids both alternating eleven-vertex traversals.",
    "why": "Saturating blue preserves avoidance. Nine peels force at least 120 blue edges, and each blue neighborhood is a red clique, so its size is at most ten. The total degree deficit from ten is therefore at most ten. At least 15 vertices have degree ten; they cannot be blue-independent, so two are adjacent. Their neighborhoods A and B are disjoint red ten-cliques, leaving a five-set X.",
    "compute": "Enumerate triangle-free graphs on X and multisets of ten blue-neighbor masks on X for each of A and B. Each mask is independent in X, and each side has an empty mask from the distinguished pair. Maximality forces a cross-pair to be blue exactly when its masks are disjoint. Prune whenever a blue-independent S in X meets fewer than |S| masks on either side: S and the untouched vertices would form a red clique larger than ten. Filter completed graphs by edge count, degrees, independence number and maximality, then search vertex orders up to reversal and graph automorphisms. For any witness, output the ordered blue edge set and independently count blue triangles on all 2,300 triples and both red rank traversals on all 4,457,400 eleven-sets; all counts must be zero."
  }
}
