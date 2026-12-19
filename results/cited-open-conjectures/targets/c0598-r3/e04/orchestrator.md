{
  "action": "deepen",
  "reason": "At k=6, the five parked-pair tests can have unrelated witnesses. Switching guard pairs on the same induced C5 forces those witnesses to support one robber strategy in one component, a stronger constraint for the unrestricted search at order 22 and above.",
  "hypothesis": {
    "idea": "Keep two cops on a nonadjacent pair of an induced C5, but let them change to any of its five nonadjacent pairs every turn. Let the third cop move freely.",
    "why": "Any such pair can reach any other in one simultaneous cop move, and every pair dominates the C5. An indefinitely evading robber therefore stays in one component of G−C5 and must have a safe reply to every choice of the next pair and the third cop’s move.",
    "compute": "For a C5 and a component X of G−C5, find a nonempty relation U(x,r), where x is the third cop’s vertex and r is in X outside N[x]. Require that for every (x,r) in U, every cycle guard pair D, and every y in N[x], some s in N[r] outside N[D] satisfies (y,s) in U. This needs only quadratically many relation variables because the next pair is independent of the current pair. Use the constraint in an unrestricted order-22 adjacency search with induced-P6 cuts; do not prune extensions merely because a partial graph fails the trap. For each survivor, exhaust chordless paths and compute the full three-mobile-cop trap covering every initial placement before claiming a counterexample."
  }
}
