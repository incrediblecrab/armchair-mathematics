[
  {
    "idea": "At k=4, n=16, look for two complementary unmatchable 8-sets, each split into odd parts of sizes 3 and 5 with no edges between them.",
    "why": "Lemma 3.2 leaves only δ≥2k+2 as a possible violation. Start with a triangle and a K5 on each side and all edges across sides. The triangle vertices have degree exactly 10, so none of their edges can be deleted. The ten K5 vertices have degree 12, so the allowable deletions are exactly the graphs of maximum degree at most two on those ten vertices. This gives an exhaustive search for this obstruction pattern, not just a sample.",
    "compute": "Enumerate deletion graphs as disjoint paths, cycles and isolates, coloring five vertices for each side up to isomorphism. For the resulting G, let p(S) count perfect matchings of G[S] by subset DP. Require p(V)>0 and p(S)>0 iff p(V−S)>0 for every 8-set S. Certify each edge uv by an 8-set S containing u,v with p(V−S)>0 and p(S)=p(S−{u,v})>0: every perfect matching on S uses uv.",
    "progress_signal": "Test an edge joining the two triangles first; if it has no witness, discard the candidate. A hit is the colored deletion graph and a witness mask for every edge, with δ=10."
  },
  {
    "idea": "Below the boundary, test k=6, n=22 graphs whose complements are circulants on Z/22Z of degree at most seven.",
    "why": "Here δ≥14 is forbidden by the conjecture. The second paper’s Theorem 2.1 makes the extension test exact: every induced 10-set must have a perfect matching. Translation symmetry lets one edge-deletion witness certify an entire cyclic distance class.",
    "compute": "Build the complement from at most three of the distance pairs ±1 through ±10, optionally including distance 11. There are only 352 choices before identifying equivalent step sets. Check all 10-sets up to translation by matching-count DP. For each distance d present in G, seek a 10-set S containing 0,d with p(S)=p(S−{0,d})>0 and p(V−S)>0; retain a matching on the outside 12 vertices.",
    "progress_signal": "Count how many edge distances have deletion witnesses, not just how many graphs pass the 10-set test. Full coverage gives a short certificate: the complement step set, the matching-table check and one witness per distance. An empty scan excludes this entire circulant family."
  },
  {
    "idea": "At k=6, n=24, search irregular complements built from six vertex classes of sizes (2,3,4,4,5,6), with the joins between classes forming a connected graph with exactly one cycle.",
    "why": "Unlike a circulant, this family has unequal neighborhood sizes. Unlike the paired odd-part construction, it prescribes no bad half: parity in clique classes and competition for partners in independent classes can force different edge types. At n=4k, an unmatchable 12-set is allowed if its complement is also unmatchable.",
    "compute": "Enumerate six-edge connected quotient graphs on six labeled classes. In the complement H, make each class a clique or an independent set and each quotient edge a complete join. Reject Δ(H)>9, ensuring δ(G)≥14. For G, tabulate perfect-matching counts by the six class occupancies: fixing one vertex, sum over partner classes with multiplicity equal to the number of available partners. There are only 12,600 occupancy vectors. Check p(V)>0 and complementary matchability for every vector of total 12; apply the forced-edge count equality to one representative of every edge type.",
    "progress_signal": "For a forced edge between classes, its endpoints must be the only selected vertices of their respective classes; otherwise swapping twins gives a matching avoiding that edge. Use this to reject uncovered types early. A hit is the quotient, the six clique flags and one verified witness vector per edge type."
  }
]
