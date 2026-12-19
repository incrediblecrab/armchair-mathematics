{
  "action": "deepen",
  "reason": "The equality-mask search leaves asymmetric four-clique graphs open at k=6. There is a necessary condition for four cops that uses no symmetry and can be tested without first fixing the clique sizes.",
  "hypothesis": {
    "idea": "Search for a P₆-free graph partitioned into four cliques in which every pair of guards in distinct cliques leaves an induced C₄ outside their closed neighborhoods.",
    "why": "Parking those guards confines the robber to the other two cliques. If every remaining component is chordal, each is one-cop-win, so a third cop suffices. A nonchordal graph covered by two cliques must contain an induced C₄: two vertices per clique with exactly a matching between them.",
    "compute": "Branch on whether two initial guards are adjacent, then add their required C₄. Repeatedly select a guard pair lacking a witness and enumerate witnesses using existing or fresh vertices, modulo clique-preserving isomorphism; prune any extension containing an induced P₆. A finite exhaustive branch closure rules out this entire family regardless of order. For any finite graph satisfying all witness obligations, solve the full three-cop game: count it as a counterexample only with an adjacency list, exhaustive P₆ exclusion, and a robber invariant giving a safe start for every placement and a safe reply to every cop move."
  }
}
