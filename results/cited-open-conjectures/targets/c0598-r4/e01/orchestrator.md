{
  "action": "extremes",
  "reason": "Let L be the maximum number of vertices in an induced path of G. The hardest admissible case for G is exactly k = max(5, L + 1): larger k only weakens the bound. Thus the first targets are a P5-free graph needing three cops and a P6-free graph needing four. Check which small k are already proved before spending search budget there.",
  "hypothesis": {
    "idea": "At the smallest unresolved k, search finite connected graphs with no induced P_k and domination number at least k − 2. Start with small graph catalogs and diameter-two families.",
    "why": "A dominating set of k − 3 vertices lets the cops capture on their first move, so excluding such graphs loses no counterexample. Diameter two is a search priority, not an exclusion rule: it limits shortest paths but need not limit induced paths.",
    "compute": "For each candidate, exhaustively extend induced paths from every vertex, rejecting it as soon as one reaches k vertices. On survivors passing the domination filter, solve the game for k − 3 cops by retrograde reachability with passes allowed. For any failure of capture, retain the adjacency list, induced-path counts by length, and a robber safety set showing that every initial cop placement admits a safe start and every cop move from a safe state permits a safe robber reply."
  }
}
