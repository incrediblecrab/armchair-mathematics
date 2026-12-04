{
  "action": "extremes",
  "reason": "The known upper bound for connected P_k-free graphs is k−2, so a counterexample must attain exactly k−2. Start at the smallest unresolved k: for k=5, the target is a P₅-free graph on which two cops lose.",
  "hypothesis": {
    "idea": "Search P₅-free graphs with domination number at least three, using the fact that every connected P₅-free graph has a dominating clique or a dominating induced P₃. Check whether k=5 is already settled before spending the search budget there; if so, move to k=6 and three cops.",
    "why": "A dominating pair lets two cops capture on their first move, so excluding such graphs loses no witnesses. The dominating-clique/P₃ split gives two concrete search classes without assuming symmetry or a particular graph family.",
    "compute": "For each candidate, exhaustively rule out an induced P_k. For q=k−3, initialize a set of states (C,r) with C an unordered q-cop multiset and r outside its closed neighborhood. Repeatedly delete a state if some legal cop move C→C′ leaves no robber reply r′ in N[r] with (C′,r′) still in the set. At the fixed point, require a surviving r for every initial C. Return the adjacency list and the surviving set as a checkable certificate; a bounded search with no witness is not a proof."
  }
}
