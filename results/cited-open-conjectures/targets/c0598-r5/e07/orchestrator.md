{
  "action": "deepen",
  "reason": "The remaining k=6 case has a dominating biclique Q. It gives the cops a move the stationary-guard tests missed: for any cross-edge ab and any p,q in Q, the opening {a,b,p} can move to {a,b,q} in one turn. If p and q are on the same side, swap through the opposite anchor. Thus the cops can keep both anchors occupied while threatening any chosen biclique contact.",
  "hypothesis": {
    "idea": "In a P₆-free graph with a dominating biclique, some cross-edge ab lets three cops clear every component outside N[a] ∪ N[b], using the one-turn relocation before releasing an anchor if needed.",
    "why": "Every safe robber vertex has a contact in Q other than a,b. Moving the third cop to that contact forces an actual robber step within the same residual component, not a pass. A component that defeats this strategy must also contain an induced C₄, C₅ or C₆: otherwise the anchors can stay while one mobile cop clears the chordal component. The hole is a structural witness, not necessarily a winning robber position.",
    "compute": "Seed a residual hole of each possible length and a cross-edge ab. Cover the hole by at most one named Q-contact per hole vertex, allowing shared contacts, either side, and arbitrary within-side edges. Prune induced P₆s. Separately name a winning robber state for {a,a,b} in the same component. For each forced reply to a contact move, branch over named or fresh vertices and enforce biclique domination by naming a contact if needed. Use these obligations only to eliminate branches. For any proposed counterexample, give its full adjacency rule, verify connectedness and induced-P₆ exclusion, and compute the unrestricted three-cop evasion fixed point for every opening."
  }
}
