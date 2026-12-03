{
  "action": "deepen",
  "reason": "At (11,3), the search over all vertex orders can be separated from the search over blue graphs. Saturating the blue graph makes every edge between the two known ten-vertex red cliques recoverable from just five other vertices.",
  "hypothesis": {
    "idea": "Search K_25 for an avoider whose blue graph is maximal triangle-free. This loses no witnesses: adding a blue edge that creates no triangle can only destroy red paths.",
    "why": "The degree and edge bounds force adjacent blue degree-ten vertices u,v. Their neighborhoods A=N(u) and B=N(v) are disjoint red ten-cliques, leaving five vertices T. Give each vertex x in A or B the mask M(x)=N(x)∩T. For x in A and y in B, xy is blue exactly when their masks are disjoint: a common blue neighbor can only lie in T, and without one a missing edge would contradict maximality. Thus G[T] and two multisets of ten five-bit masks determine the entire unordered graph.",
    "compute": "Enumerate triangle-free G[T] up to isomorphism and mask multisets up to its symmetries and exchange of A,B. Each mask is independent in G[T], and each multiset contains an empty mask for its anchor. Prune by maximum degree 10, at least 120 blue edges, and no independent eleven-set. For each surviving graph, solve for a vertex order, breaking ties among identical masks on the same side. Return any successful ordered blue edge mask and independently count blue triangles and both red alternating traversals on all eleven-subsets; all three counts must be zero. Claim exclusion only if both the graph and order searches finish exhaustively."
  }
}
