{
  "action": "deepen",
  "reason": "Order 21 is the first unresolved case for k=6. A second guard reduction makes the proposed 14-vertex core search smaller: its starting graphs need at most 10 vertices.",
  "hypothesis": {
    "idea": "Generate every possible fold-free 14-vertex core H from the graph left outside the closed neighborhood of a maximum-degree vertex u of H.",
    "why": "Writing d=deg_H(u), we have 3≤d≤6: a connected graph of maximum degree at most two needs at most two cops, and the ambient degree bound is six. Thus F=H−N_H[u] has 13−d vertices, between seven and ten. At least one component of F is not cop-win; otherwise one cop guards u while the other clears the robber’s component.",
    "compute": "Enumerate F up to isomorphism, retaining disconnected cases with a non-cop-win component. Add u and its d neighbors by enumerating their attachments and mutual edges. Prune if a guard at u and one mobile cop can already clear every fixed component using only decided edges. Keep connected, fold-free, P₆-free cores requiring at least three cops. Extend each by an outer guard v and six neighbors, enforcing the same 14-vertex core condition at every degree-six vertex. For any final survivor, save its adjacency, check all 54,264 six-vertex subsets for induced P₆, and compute a closed three-cop evasion set covering all 1,771 initial placements."
  }
}
