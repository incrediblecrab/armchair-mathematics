{
  "action": "deepen",
  "reason": "A counterexample at k=6 needs more than a failing single gateway. For every root v, some robber component H outside N[v] must admit two nonadjacent gateways x,y with incomparable masks M_z=N(z)∩H, and two mobile cops must still lose when allowed to use both gateways while a third guards v.",
  "hypothesis": {
    "idea": "Test whether any P₆-free component can sustain this incomparable gateway pair. Choose x maximizing |M_x| among gateways touching H.",
    "why": "From v,x,x let D be the robber’s component in H−M_x. Choose a∈M_x touching D and move to x,a,a. If x covers every gateway touching D, the robber stays in D. Each component K of D−N[a] has a neighbor b∈N_D(a) complete to K: otherwise an edge st of K distinguishing b gives the induced path v,x,a,b,s,t. Keeping x,a fixed and moving the other cop to b then leaves no safe reply. Thus failure requires a gateway y nonadjacent to x touching D. Since M_y meets D and |M_y|≤|M_x|, the masks are incomparable.",
    "compute": "Search rooted cores of order at least 12 for legal incomparable pairs. Prune before game search: each p∈M_y−M_x must be complete or anticomplete to each component of H−(M_x∪M_y), since a distinguishing edge st induces x,v,y,p,s,t. Apply this in both directions. On survivors, compute the exact two-mobile-cop fixed point with cops in H+v+x+y and robber confined to H. A surviving pair is only a seed; require exact P₆ exclusion and unrestricted three-cop evasion on any completed graph."
  }
}
