{
  "action": "deepen",
  "reason": "Vertex minimality strengthens the stationary-guard test: every component outside N[v] must defeat two mobile cops while v is guarded, not just the component of a winning robber start. This gives a necessary condition at each marked vertex of the remaining triangle–biclique seeds.",
  "hypothesis": {
    "idea": "The triangle–biclique branches may close if every marked x outside N[v] must connect, outside N[v], to a residual hole for each choice of second guard a.",
    "why": "Let G be a smallest P₆-free counterexample and D any component of G−N[v]. Mapping D to v and fixing all other vertices projects legal robber moves to moves or passes in G−D. Three cops win there by minimality. At projected capture, either the robber is caught or a cop at v pins it in D. Thus for every a, D−N[a] must contain an induced C₄, C₅ or C₆: otherwise a second cop can park at a and the third wins in the robber’s chordal component.",
    "compute": "Branch on a triangle meeting a minimum dominating biclique. For each marked v, x outside N[v], and second guard a, enumerate a hole outside N[v]∪N[a] and a path from x to that hole avoiding N[v]. Four edges suffice because a shortest path in D is induced. Allow new connector vertices and shared holes; do not assume seed components remain separate. Branch first on the obligation with the fewest P₆-free extensions, and run the exact three-cop game on any explicit candidate."
  }
}
