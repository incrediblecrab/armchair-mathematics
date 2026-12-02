{
  "action": "deepen",
  "reason": "The single-root tests leave a different obstruction untested: each fragment may be colourable, yet its two ports may impose constraints that cannot close around a cycle. An exact finite-state search can test rings of arbitrary length without guessing a length bound.",
  "hypothesis": {
    "idea": "A ring of two or more edge-deleted cubic graphs, possibly of different types, is uncolourable. Start with Petersen minus an edge, then add fragments obtained by deleting a nonbridge edge from small simple cubic graphs.",
    "why": "The two ports of each fragment are nonadjacent. A path using two distinct joining edges therefore has length at least 4, so every forbidden equal-colour pair is detected either inside one fragment or across one join. Joint port constraints are thus exact, not a heuristic.",
    "compute": "For each fragment and orientation, enumerate the realizable pairs of port profiles. A profile records, for each colour of radius s, the distance to its nearest vertex, capped at s (use s if absent). Profiles p,q may meet across a join exactly when p_s+1+q_s>s for each of the four colours, treating the two 1-colours separately. Form each Boolean transition matrix as the fragment relation followed by join compatibility. Starting with all two-fragment products, append matrices breadth-first, deduplicating products and retaining a witness word. A product with no diagonal entry gives an uncolourable ring: output its explicit edge list and independently certify UNSAT from its full distance matrix. If closure saturates without a hit, that rules out every ring over the tested library."
  }
}
