[
  {
    "idea": "Test shortened quaternary Lee-metric syndrome graphs, where each coordinate step has order four rather than two.",
    "why": "Shortening can change the number of shortest paths into the last few shells. Unlike a parity-doubled binary code, taking the same step twice reaches a nonzero syndrome. The resulting graphs need not be antipodal.",
    "compute": "For m=7,8, take G=Z/4 × W₂(F_{2^m}), writing Witt addition as (x,y)+(z,w)=(x+z,y+w+xz). Fix a primitive polynomial and its root α. Use generators ±(1,(t,0)) for t outside the binary span of the first h powers 1,α,…, with h=0,2,m−2 (the empty span is {0}). In the generated subgroup, BFS from zero and check all three neighbor counts at every vertex of each shell; translation makes this a full regularity test. There are at most 262144 states. For regular survivors compute the cosines by (7); the eigenvalues are integers since inverse-paired characters take values summing to 0 or ±2.",
    "progress_signal": "For each survivor of diameter d≥5, record the largest interior margin min(R_i−R_{d−1},R_i−R_d), over d/2<i≤d−2, as a rational number. Only a positive margin is a hit; retain the field polynomial, deletion dimension and intersection array to reproduce it."
  },
  {
    "idea": "Search graphs on flags of generalized hexagons and octagons, allowing adjacency to be a union of Weyl-distance relations rather than ordinary incidence.",
    "why": "Flags distinguish the two alternating sequences of point and line moves. Changing adjacency can merge these sequences into new distance shells. The point-graph calculations in [3] do not test those metrics.",
    "compute": "Use split Cayley hexagons H(q) for q=3,5,7,11 and Ree–Tits octagons of order (q,q²) for q=2,8,32. Enumerate inverse-closed unions of nonidentity Weyl relations: at most 4096 unions per geometry. Compute BFS and neighbor counts in the 12- or 16-element dihedral Hecke basis. For a shell C and adjacency union U, the coefficient of T_w in T_C T_U counts neighbors in C from a flag of Weyl distance w. Reject disconnected unions and any shell on which the counts differ.",
    "progress_signal": "For a regular survivor, isolate the second-largest root of its shell matrix and compute u by (7). Report the geometry, q and Weyl words of U if both i²(1−u_e)−e²(1−u_i) are strictly positive for the same eligible interior i and e=d−1,d. This certifies the signs without rounding or constructing the full flag set."
  },
  {
    "idea": "Test normal Cayley graphs of the Schur double covers 2.A_n for n=11,12,13, varying which lifts of short permutation cycles are edges.",
    "why": "Words with the same projected permutation can end at different lifts, so projected cycle type alone does not determine the terminal shells. Diameter is not the first obstacle: with only 3-cycles and double transpositions, reaching an 11-cycle requires at least five moves because each move uses only two transpositions.",
    "compute": "Enumerate inverse-closed unions of conjugacy classes above cycle types (3), (2,2) and (5). Use the exact character table to multiply class sums. Starting at the identity, BFS on their supports; for each shell its class sum times the generator sum gives the per-element neighbor counts, which must be constant on every target shell. Discard disconnected and nonregular cases. For survivors, independently identify θ₁ as the second-largest distinct character ratio Σ_{s∈S}χ(s)/χ(1), then use (7).",
    "progress_signal": "A certificate consists of n, the lifted class labels, the verified array and exact positive differences against both endpoint scores at one interior index. If regularity fails, two classes in the same shell with unequal backward or within-shell counts give a short, checkable exclusion instead."
  }
]
