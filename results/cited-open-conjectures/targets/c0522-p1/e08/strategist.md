[
  {
    "idea": "At (k,n)=(6,24), test every single degree-preserving switch of the logged S4 example, without requiring the switched graph to retain translation symmetry.",
    "why": "The seed passes complementary-half closure and has a certified forced edge, but only one forced difference class. A switch can destroy alternative matchings for previously dispensable edges while keeping the minimum degree exactly 14.",
    "compute": "Starting from the logged connection set D={2,5,6,9,10,13,17,18,22}, replace two disjoint complement edges by either absent cross-pair. There are at most 11,556 moves before symmetry reduction. Cache the seed's matching counts p(S). A half with four edge-disjoint perfect matchings retains at least two after any switch, so it can neither fail closure nor witness an edge. For all remaining halves and their complements, update counts exactly by expanding over disjoint subsets of the four changed edges, with a minus sign for each removed edge.",
    "progress_signal": "Among graphs with zero closure mismatches, report the smallest number of dispensable edges, not the number of old difference classes hit. Zero is decisive: output the switch and, for every edge uv, a half S with p(V-S)>0 and p(S)=p(S-{u,v})>0."
  },
  {
    "idea": "At (6,24), search irregular complements H of minimum nonedge codegree four, rooted at a degree-eight vertex v whose eight neighbors induce two disjoint edges.",
    "why": "This branch has almost no incidence slack. Write A=N(v) and let B be the other 15 vertices. Codegree requires at least 60 A-B edges; the degree-nine cap allows at most 8·8−4=60. Thus every B vertex meets exactly four rows of A, the four rows on the two edges have size seven in B, and the other four have size eight. H[B] must have degrees four or five.",
    "compute": "Pilot H[B] obtained by deleting vertex 0 from each of the 21 circulants on Z/16 with steps {8,±i,±j}, 1≤i<j≤7, and from the 16-vertex folded 5-cube. Do not impose core symmetries on the incidences. Enumerate seven- and eight-element row masks. For an isolated A-row P, every b outside P needs at least four core neighbors in P; for a paired row, membership of b in its partner supplies one additional common neighbor. Assemble four single rows and two row pairs, enforcing column size four and all nonedge codegrees before running the exact half test.",
    "progress_signal": "Count surviving incidence assignments separately from closure passes and minimality passes. An empty row-mask table or exhausted assembly excludes that core for every incidence labeling; a positive result needs the eight masks and a forced-half certificate for every edge of G."
  },
  {
    "idea": "Test graphs on the edges of a root R in which adjacency means disjointness, not incidence. Use R=K(3,8), K(4,6), K(5,6), and K9 at k=6,6,8,9 respectively.",
    "why": "These are complements of line graphs, so the logged line-graph component-parity test does not apply. Their (n,δ) pairs are (24,14), (24,15), (30,20), and (36,21), all in the forbidden range. Each graph is edge-transitive: one forced pair, rather than a collection of distinct edge witnesses, suffices for minimality.",
    "compute": "Enumerate root-edge subsets F of size n−2k up to row and column permutations for the rectangles, or as unlabeled 18-edge graphs on nine vertices for K9. Compute p(F) by pairing a fixed root edge with each disjoint root edge in F and recursing. Check p(E(R)−F)>0 implies p(F)>0 on every orbit. On passing orbits, only pairs in one recovered perfect matching need testing for forcedness.",
    "progress_signal": "After closure passes, minimize p(F)−p(F−{a,b}) over exterior-matchable F and disjoint root edges a,b with p(F−{a,b})>0. A zero gives an explicit witness whose images certify every edge deletion; a positive minimum proves every edge dispensable for that root."
  }
]
