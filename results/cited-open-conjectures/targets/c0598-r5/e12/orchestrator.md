{
  "action": "deepen",
  "reason": "A dominating 3+3 biclique gives a necessary evasion condition that can be tested without relying on the unaudited four- and five-vertex reductions. Any cop triple in the biclique can move to any other in one turn: keep common vertices and match the remaining moves across shores, using Hall’s theorem.",
  "hypothesis": {
    "idea": "Test whether three cops always win on a P₆-free graph with a dominating 3+3 biclique Q, using moves inside Q first and then moves that send one cop outside it.",
    "why": "Every triple in Q dominates Q. Let R be the union of robber positions surviving at some Q-triple, and write S(y)=N(y)∩Q. For each r in R, no three vertices of Q can hit every S(y) for y in N[r]∩R: the cops could move to that triple and leave r no surviving reply. Thus each r needs at least four distinct local replies, counting a pass; if there are exactly four, their contact sets must be pairwise disjoint.",
    "compute": "Enumerate internal shore edges up to symmetry. Start with one shore occupied and name a safe robber r; switching to the opposite shore forces an adjacent reply x whose contacts lie entirely in the initially occupied shore. Branch on compatible contact masks, reject induced P₆s, and require replies to all 20 target triples to coexist in the same graph. For surviving roots, move one cop onto x and the other two onto any chosen pair of the opposite shore; allow replies back into Q. Count a refutation only for a rebuilt finite graph with exact P₆ exclusion and a nonempty unrestricted three-cop fixed point at every opening."
  }
}
