[
  {
    "idea": "Use the two- and three-repair proposals to certify the exchange ledger and its closure, rather than searching the excluded rows again.",
    "why": "This addresses the main proof gap at low cost: the ledger must hold for arbitrary repairs on one graph, not just for selected path orders.",
    "compute": "For outsider sets A,B at distance p=|A−B|, let z count absent complement edges across (A−B)×(B−A). Orient the pair so A's copy has fewer or equally many absent chords. If i of its path vertices lie in B−A, their total degree available for chords is at most i(d−p)+z. Present chords internal to those i vertices are counted twice in that degree sum; absent internal chords can be charged to B's absent-chord count. Together they account for at least Q(i) chord slots. Use this count to check the second ledger inequality, and the untouched chord slots on at least max(k−p,0) positions to check the first. For large p, verify z<(p−T)(T+1): each bank then has at most T vertices of cross-degree at most T, forcing a cross edge with both degrees above T. Any repair of that edge has at most k−1 neighbors of either endpoint inside its copy, so its outsider set is within distance <P of both A and B.",
    "progress_signal": "Reproduce the 133 distance tests and all 13 large-distance contradictions with exact integers. The final triangle contradiction must use the same third repair for both distances. A failed check identifies a reduction to revisit, not a counterexample."
  },
  {
    "idea": "Use marked-clique witnesses as an independent specification for the t=2 shard generator.",
    "why": "The RUP checks establish UNSAT for the generated clauses. The remaining question is whether every putative reduced graph would satisfy one of those formulas. This audit needs no new path search.",
    "compute": "For each present complement edge xy, the reference predicate is: some s-set C disjoint from x,y has xy as the only complement edge on C∪{x,y}. Do not forbid cliques elsewhere. Canonically map each admissible root and ordered two-cover to its shard using the cover-edge bit and four outside adjacency counts. For every retained shard, give the assignment from a graph and its chosen witnesses to the CNF variables, including degree and edge-count auxiliaries. Regenerate the clauses and bind the checked proof for each shard to those exact clauses.",
    "progress_signal": "A reproducible generator and checker account for every shard, justify each discarded class, and verify the semantic-to-CNF implication for all 459 retained shards. This closes the encoding question that the archive hash alone cannot settle."
  },
  {
    "idea": "Keep the uniform permutation bound for marked repairs; drop the fixed-order clique-mask searches.",
    "why": "It gives an inexpensive structural consequence independent of the root charge: for k≥4 and m=n−s≥5, a counterexample would already contain a host clique of size s+2 before any repair.",
    "compute": "Fix one repair per missing pair. In a random vertex order, count a mark if both endpoints precede everything outside some repaired (s+2)-clique containing it. Different marks cannot both count. For q eligible consecutive path edges, the event probability is q/binom(m,2)−(q−1)/binom(m+1,2): each new clique event overlaps the preceding union exactly where it overlaps its predecessor. Thus D+2((k−2)A+B)/(m+1)≤binom(m,2), where A counts center–center marks and B center–internal-path marks.",
    "progress_signal": "Without an original (s+2)-clique, every path-edge clique in each repair must contain the mark. Their intersection is the center set, so A=D. Substitution gives D≤binom(m−1,2), below the strict deficit threshold."
  },
  {
    "idea": "Retain the exterior-rank test as a general exact compatibility certificate, not as a four-copy search at an excluded parameter.",
    "why": "It tests simultaneous repairs while allowing arbitrary helper reuse. Its cost is exact linear algebra on specified placements; its limitation is that low rank does not certify a graph.",
    "compute": "Assign label j the vector v_j=(1,j,…,j^(m−1)) over the rationals. For each repaired (s+2)-clique take the determinant functional on wedges using its m−2 outside vectors. A clique containing its mark separates that missing-pair wedge from every other one, so the D missing-pair wedges are independent. Within each placement's span of functionals, take the kernel of evaluation on its mark; sum these kernels across placements and compute their rank r by exact elimination.",
    "progress_signal": "The checkable bound is D≤binom(m,2)−r. A uniform certificate with r≥sat(m,P_k) would prove the required lower bound for the class it covers; an individual rank calculation excludes only its specified placements."
  }
]
