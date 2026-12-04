{
  "action": "deepen",
  "reason": "The evidence favors the fractional bound, but pair coverage does not rule out a six-vertex obstruction. Test that obstruction at order 32 by reversing from a failed independent triple rather than enumerating all 32-vertex graphs.",
  "hypothesis": {
    "idea": "A planar triangle-free subcubic graph G with 32 vertices and α(G)=12 has a six-set S met at most twice by every maximum independent set.",
    "why": "By R(3,3)=6, S contains an independent triple T. Its largest extension has size 3+α(G−N[T]), so α(G−N[T])≤8. Since |N[T]|≤12, the independence theorem forces the residual core to have exactly 20 or 21 vertices and independence number exactly 8. Its slack 8α−3n is therefore only 4 or 1, respectively, and is additive over components.",
    "compute": "Enumerate cores using the component slack budget, including disconnected cores; start with order 21, where exactly one component has slack 1 and all others are tight. Complete each core by adding T and its open neighborhood, retaining planar triangle-free subcubic graphs with α=12. Discard any vertex outside T that occurs in a maximum set with two members of T: it cannot belong to S. Test triples of surviving vertices to complete S. For a hit, output the edge list and certify weights 4+1_S: W=134, and M≤50 because a 12-set meets S at most twice while a smaller set weighs at most 4·11+6=50. Thus 8M≤400<402=3W."
  }
}
