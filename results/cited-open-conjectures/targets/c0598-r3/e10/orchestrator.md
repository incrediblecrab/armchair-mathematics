{
  "action": "deepen",
  "reason": "The open order-24 cases all require a dominating biclique. Two cops on opposite sides can swap sides in one turn to occupy any new cross-pair. This traps the robber in one component outside the biclique and tests all guard switches without relying on the residual census.",
  "hypothesis": {
    "idea": "Every remaining order-24 candidate loses to two cops maintaining a cross-pair on its dominating biclique and one roaming cop.",
    "why": "Let D=A∪B be the biclique. Every cross-pair dominates D, so a surviving robber stays in one component U of G−D. If each U can be covered by N[a]∪N[b]∪N[h] for some a∈A, b∈B and h∈V(G), three cops win: observe U, walk the roamer to h while maintaining a cross-pair, then switch to a,b. The covering triple need not be the same for different components.",
    "compute": "Search Δ=7,8,9 rooted at a minimum dominating biclique. Each anchor on a nonsingleton side needs a distinct outside vertex adjacent to no other anchor, or that anchor could be deleted. Apply the component-cover test first. For each surviving U initialize K_h=U−N[h] for every roamer position h. Repeatedly delete r from K_h if some h′∈N[h] and cross-pair a,b leave no reply in (N[r]∩K_h′)−(N[a]∪N[b]). Reject U if its kernel empties: the roamer can walk to any placement while the guards keep the robber in U. On partial graphs use only forced cop moves and threats, but allow all possible robber moves. Reject a graph only when every U fails. Test completed survivors for induced P6 and unrestricted three-cop evasion; a nonempty restricted kernel alone is not a counterexample."
  }
}
