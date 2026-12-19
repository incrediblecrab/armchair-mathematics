[
  {
    "idea": "At (k,s,m)=(6,4,11), look for two distinct missing edges whose repaired copies omit disjoint five-vertex sets.",
    "why": "This leaves almost no freedom in the complement J. Let H1 and H2 be the two proposed copies, and M the pairs required by neither. At most 25 pairs run between the omitted sets; every other pair in M must be one of the ten path chords of H1 or H2. Thus |M|≤45, while a win needs e(J)≥46. Apart from the two repaired edges, at least 44 pairs of M must be present.",
    "compute": "Fix H1 and enumerate placements of H2 modulo permutations of the first center, permutations of the first omitted set, and path reversal. Keep only |M|≥44. Choose one repair edge from E(H1) minus E(H2) and one from E(H2) minus E(H1); complete J with all of M or all but one pair, retaining e(J)≥46. Test target-freeness and every single-edge deletion of J.",
    "progress_signal": "A hit has at most 59 host edges versus the conjectured 60. If the enumeration is empty after verification, every two witnesses for distinct repairs in any counterexample at these parameters must have intersecting omitted sets."
  },
  {
    "idea": "For k=5, s=4 and m=9,10,11, test whether a counterexample of minimum degree at least six retains an independent set of size n−7, without retaining a universal clique.",
    "why": "Large independent leaf sets are cheap in path-saturated constructions. Preserving independence does not require preserving the tree blocks: the other seven vertices can induce an arbitrary graph, and different repairs can use different four-cliques there. The degree bound makes this entire structural class small enough to exhaust.",
    "compute": "Enumerate the 1,044 unlabeled graphs on a seven-vertex cover C. Each of the p=m−3 independent vertices sees either all of C or all but one specified vertex, so enumerate multiplicities of just eight neighborhood types. If z see all seven, the exact cost is e(C)+6p+z; the respective strict caps are 48, 53 and 58. Discard universal vertices and degree violations. For each survivor and each repair, enumerate four-cliques and test their common neighborhoods for a five-vertex path.",
    "progress_signal": "Record the minimum number of failed repairs among strictly cheaper target-free hosts, separately for each m. Zero gives a certificate by listing the cover, multiplicities and repair witnesses; a positive minimum excludes every host in the stated class, not just a choice of leaf blocks."
  },
  {
    "idea": "At k=7, test three equal cyclic layers with distance-dependent edges rather than a distinguished clique core.",
    "why": "Partial adjacency between layers lets a repaired edge change which layer supplies center vertices. This is not a cycle blow-up: a vertex can see some but not all of another layer. The first admissible odd long-path case, a7=14, is reachable with only 21 binary choices.",
    "compute": "Use vertices (r,i) in three layers with i modulo h, for h=6,7. Require invariance under simultaneous rotations and reflection. In each layer choose any subset of the three nonzero undirected distances; between each pair of layers choose any subset of the four distances including zero. Enumerate 2^21 masks per h. Test s=4 for h=6 and s=4 through 7 for h=7, with m=3h−s. Filter by the strict cap binom(s,2)+s*m+m−2 and the common-s-clique condition. Check the original graph and one addition per missing-edge orbit by exact clique and seven-vertex-path search.",
    "progress_signal": "For a hit, give the distance masks, certify that every original s-clique has a P7-free common neighborhood, and give a center and ordered path for each repair orbit. Orbit symmetry then certifies every individual addition; an empty scan excludes only these two layer sizes and the stated symmetry."
  }
]
