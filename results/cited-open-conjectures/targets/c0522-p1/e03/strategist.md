[
  {
    "idea": "At (k,n)=(5,20), exhaust the case where both complementary unmatchable halves of G split as 3+7, without imposing any symmetry on the edges between halves.",
    "why": "In H=complement(G), each three-side uses its entire degree budget on its seven-side. Pick one vertex from each three-side. Their H-neighborhoods are disjoint, so the log's switching argument forces their deletion witness to use pools of sizes 2+6, 4+4, or 6+2, completely joined in H. Each pool vertex has only four degree slots left, so only 4+4 works. That K4,4 saturates eight more vertices.",
    "compute": "Fix the two K3,7 blocks and the forced K4,4 between their seven-sides. Only six vertices still have degree slots, three on each side; enumerate the at most 2^15 graphs on them and discard degree violations. Compute exact matching counts using occupancies of the four frozen twin classes and six individual vertex bits. Test complementary-half closure, then the forced-edge equality for every G-edge orbit.",
    "progress_signal": "A survivor gives an adjacency list, a closure table, and a witness half per edge orbit. If none survives, the entire paired 3+7 case is excluded, not just its symmetric completions."
  },
  {
    "idea": "At (6,22), search for an irregular complement whose missing edges are protected by different Tutte barriers. Seed H with disjoint copies of K6 minus one edge and K3,3,3 minus one cross edge.",
    "why": "The two specified missing edges already have different reasons they cannot be added: one completes a six-clique, the other leaves three odd triples after removing one vertex from a 10-set. Here the second paper makes universal 10-set matchability necessary. By Tutte, it is equivalent to H avoiding every complete multipartite subgraph with t+2 odd parts totaling 10−t vertices, for 0≤t≤4: even components and surplus pairs of odd components can be merged into odd parts.",
    "compute": "Run 32 seeded greedy completions of the remaining pairs, adding a pair only if degrees stay at most seven and it creates no forbidden multipartite subgraph. Only embeddings using the new pair need testing. At each terminal H, retest every missing pair ignoring the degree cap. For a fully saturated result, verify the 10-set matching counts directly and record, for each G-edge, a residual set killed by deletion and a perfect matching on its exterior.",
    "progress_signal": "Count missing pairs that remain addable when the cap is ignored. Zero is the criterion for direct certification; a positive count rejects that completion only. Being maximal under the degree cap is not evidence of minimal extendability."
  },
  {
    "idea": "Search noncirculant edge-transitive G at (5,20), (6,22), and (8,26), where one genuine deletion witness would certify every edge.",
    "why": "The target degree exceeds n/2, so G is connected and nonbipartite. A connected edge-transitive graph that is not vertex-transitive is bipartite. Thus a transitive-group catalogue covers this hypothesis exactly, without requiring a cyclic labeling, twin classes, or a particular Tutte barrier.",
    "compute": "For each catalogued transitive permutation group of degrees 20, 22, and 26, take each orbit on unordered pairs of valency at least 2k+2 as the entire edge set. Canonically deduplicate and discard graphs whose automorphism group contains an n-cycle. For one edge uv, scan stabilizer-orbit representatives of 10-sets S containing u,v for p(V−S)>0 and p(S)=p(S−{u,v})>0. Only then test extendability on all 10-set orbits, using complementary closure rather than universal matchability at order 20.",
    "progress_signal": "One witness, the edge-transitivity generators, and the closure counts certify a survivor. If there is none, counts of distinct graphs rejected by the witness and closure tests give an exhaustive exclusion for these three noncirculant edge-transitive families."
  }
]
