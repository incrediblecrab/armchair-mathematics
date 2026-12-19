[
  {
    "idea": "Search for a counterexample with just one vertex outside a prospective copy: k = 4 or 5 and n = s+k+1.",
    "why": "In the complement F, a copy exists exactly when some F−z has all its nonisolated vertices embeddable in the complement of P_k. This makes the search finite even though s is unbounded: a counterexample of least s at fixed k and n−s has no universal vertex by Proposition 2.4 and the s=3 theorem, so F has no isolates.",
    "compute": "For any edge ab of a critical F, a successful deletion vertex z for F−ab cannot be a or b. Consequently each endpoint has degree at most (k−2)+1+1 = k in F. Generate F−z as a subgraph of the complement of P_k plus one edge ab, allowing new endpoints; then attach z with degree at most k, allowing new leaves. This uses at most 2k+3 vertices. Keep s=n−k−1 ≥ 4. The strict edge targets are |E(F)| ≥ 7 for k=4 and ≥ 11 for k=5, by Theorem 2.1.",
    "progress_signal": "A hit gives an edge list, failure of the embedding test for every z in F, and a successful z and embedding for every F−ab. Exhaustion without a hit rules out both entire n=s+k+1 slices."
  },
  {
    "idea": "At (s,k,n) = (4,6,14), look for a minimum-degree-six host built around K4 joined to two disjoint three-vertex paths, with the four remaining vertices inducing C4.",
    "why": "Joining endpoints of the two paths already witnesses saturation for that missing edge. The ten-vertex seed costs 34 edges. Each cycle vertex needs at least four seed neighbors, so the host costs at least 34+4+16 = 54 edges, exactly one below the conjectured 6+40+9 = 55. Thus a counterexample of this shape has no spare seed chords and exactly four seed neighbors per cycle vertex.",
    "compute": "Enumerate the four neighbor sets as 4-subsets of the ten seed vertices. Opposite cycle vertices must have a common K4 by Proposition 2.5; their two common cycle neighbors are nonadjacent, so their seed sets must overlap in at least three vertices. This leaves at most 210²·25² labeled assignments before symmetry reduction. For each survivor, test for a P6 in the common neighborhood of each 4-clique, both before and after each single missing-edge addition.",
    "progress_signal": "Four neighbor sets suffice to specify a 54-edge hit. Certify it with the negative base test and a 4-clique plus ordered six-vertex path for every missing edge; zero hits eliminates this entire seed-and-cycle configuration."
  },
  {
    "idea": "Target the odd-order P4 penalty with two cyclic layers rather than a fixed center: k=4, s in {5,7}, and n=2h for h in {9,10,11}.",
    "why": "For odd m=n−s, sat(m,P4)=(m+3)/2, two edges more than at m−1. A graph in which different missing edges use translated center cliques could avoid that extra cost. Two layers allow different degrees while keeping the search small.",
    "compute": "On each copy of Z/h choose an independent mask of undirected cyclic distances; choose a third mask of shifts j for edges from (0,i) to (1,i+j). There are at most 2^21 mask triples per order before symmetry reduction. Apply the strict edge budget first; for example, at (s,n)=(5,18) it is |E(G)|<83. Reject any base graph with a P4 in the common neighborhood of an s-clique. Then add one missing edge, not its whole orbit, for each translation-orbit representative and repeat the copy test.",
    "progress_signal": "A hit is three masks and an exact edge count, with a center and ordered path for each missing-edge orbit; translations supply all remaining witnesses. If there is no hit, report the minimum saturated edge count attained per parameter pair, or that no saturated mask exists there."
  }
]
