{
  "action": "deepen",
  "reason": "The ring census tested four-terminal fragments in a topology where each fragment meets only two others. Wiring five fragments as a K5 makes each meet four distinct neighbours. Pairwise compatibility then need not imply a global four-colouring, and the existing boundary signatures can test this without enumerating every graph.",
  "hypothesis": {
    "idea": "Place one four-terminal fragment at each vertex of K5 and join one terminal pair along each edge. Search for fragments and port orders whose boundary constraints are jointly satisfiable with five colours but not four.",
    "why": "If a fragment forces its four terminals to share a colour in every four-colouring, five such fragments would force a proper four-colouring of K5, which is impossible. Use this as a search heuristic, not a requirement: weaker terminal constraints may suffice in combination. Five-colour feasibility must be checked separately.",
    "compute": "For each fragment and port order, tabulate the allowed colours at both ends of all four cut edges for palettes 4 and 5. Select five ordered fragments subject to a global five-colour boundary witness. For each candidate, solve the four-colour boundary CSP exactly. If it has a solution, block every fragment tuple accepting those same five local boundary patterns; that one solution certifies all such tuples. If it has none, output the assembled adjacency list, extend the five-colour witness to every vertex, and independently certify four-colour impossibility on the full graph by exhaustive palette-normalized search or a checked SAT refutation."
  }
}
