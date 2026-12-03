[
  {
    "idea": "Upward at (3,33), T=80: order a balanced blow-up of the eight-vertex Möbius ladder instead of a pentagon.",
    "why": "Use ten copies of each label in Z/8, with red edges exactly at label differences ±1 or 4. Every ordering is red-triangle-free. The largest blue clique has 30 vertices, leaving two vertices of slack below the allowed blue path maximum of 32. The red degree sum is 2400, above the peeling requirement of 2352.",
    "compute": "For each permutation (a,b,c,d,e,f,g,h) of the labels and q in {1,2,5,10}, concatenate (a^q b^q)^(10/q), (c^q d^q)^(10/q), (e^q f^q)^(10/q), (g^q h^q)^(10/q). Label rotations and reflections leave only 10,080 cases total without reversing vertex order. Compute the longest left-starting blue alternating path by interval DP with row and column maxima.",
    "progress_signal": "Report the minimizing permutation, q, and exact path length. A length at most 32 gives an explicit counterexample; independently certify zero red MC₃ and zero blue AP₃₃ on its 80 vertices. A minimum of 33 misses by exactly one vertex but rules out this entire word family."
  },
  {
    "idea": "Upward at (6,6), T=28: glue two ordered 14-vertex graphs across a cut where every possible red MC₆ must split exactly 3+3.",
    "why": "Give each half three ranks and colour an internal edge red exactly when the rank strictly increases from left to right. Neither half has a red four-vertex increasing path. Consequently, a red MC₆ exists exactly when a red triple i<j<k on the left and a red triple x<y<z on the right have both kx and iz red. This makes every red obstruction a binary conflict on cut edges, without fixing any cut edge by distance.",
    "compute": "Enumerate half-words with rank multiplicities a permutation of (5,5,4); discard those containing a blue AP₆. Retain the words minimizing and maximizing the number of distinct endpoint pairs of increasing red triples, breaking ties by most rank inversions and then lexicographically. For each of the at most four ordered pairs of retained halves, solve on the 196 cut edges: forbid the binary conflicts and require a red edge on every prescribed AP₆ not already blocked internally.",
    "progress_signal": "A SAT filling yields 28 explicit rows to certify by counting both patterns. Checked UNSAT for a pair excludes every possible cut colouring for those halves, not just local repairs; it is not an unrestricted upper bound."
  },
  {
    "idea": "Downward at (7,5), T=26: test unrestricted impossibility on 25 vertices using an exact row-threshold characterization of AP₅ avoidance.",
    "why": "A blue AP₅ is exactly a path a–e–b–d–c with a<b<c<d<e. Thus each row b admits a threshold t_b: before it, every blue bj must have b as the last blue predecessor of j; after it, every blue bj must have b as the first. Take t_b to be the first column violating the last-predecessor condition, or 26 if absent. At equality neither condition is needed. This is restrictive here: the red neighbourhood splits into five blue cliques by increasing-path rank in cyclic order after its vertex, so red degree is at most 20. At least 50 edges must therefore be blue, but at most 47 can be first or last in their column.",
    "compute": "Encode the thresholds with order variables, leaving every edge colour free. Impose the before/after rules and add a blue-edge clause for each red MC₇ candidate, lazily if useful; there are only 480,700 seven-sets. Run proof-producing SAT on N=25, with no template, endpoint, or symmetry assumptions.",
    "progress_signal": "A checked UNSAT proof certifies R(7,5)≤25<26. Conversely, a model with independently verified zero counts on 25 vertices rules out this downward hypothesis, without claiming agreement at 26. A timeout decides neither."
  }
]
