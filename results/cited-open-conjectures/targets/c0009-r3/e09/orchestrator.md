{
  "action": "deepen",
  "reason": "At (10,3), a degree-sum argument reduces the unrestricted K_22 search to four or five exceptional vertices. This removes the host-reflection and signed-square assumptions that limited earlier searches.",
  "hypothesis": {
    "idea": "A maximal triangle-free blue graph on 22 vertices may admit an order avoiding both red alternating traversals on ten vertices. Search these graphs up to isomorphism, then search their orders without assuming symmetry.",
    "why": "Saturating blue preserves avoidance. The peel bound gives m≥91 blue edges, and every blue neighborhood is independent, so Δ≤9. Some blue edge uv has d(u)+d(v)≥17: the average endpoint-degree sum over blue edges is Σd(x)²/m≥4m/22>16. Thus the disjoint independent sets A=N(u), B=N(v) have sizes 9+9 or 9+8. Only four or five vertices X remain.",
    "compute": "Enumerate triangle-free graphs on X and multisets of independent X-neighborhood masks for A and B, with empty masks for v and u. Maximality forces an A–B edge exactly when its masks are disjoint. Prune by m≥91, Δ≤9 and independence number ≤9; in the 9+8 branch exclude graphs with an adjacent 9+9 pair already covered. Deduplicate and search linear orders, lazily forbidding each witnessed red traversal. For any survivor, output the ordered blue edge list and independently count blue triangles on all 1,540 triples and both red traversals on all 646,646 ten-sets. Zero counts certify R_ref≥23 against the prediction 22."
  }
}
