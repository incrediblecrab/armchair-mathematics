[
  {
    "idea": "Search interleaved 11-site colorings at (9,4) first, then transfer to (10,4). Color red at cyclic site distance at most two. Start on 28 vertices with site totals (3,2,3,2,3,2,3,2,3,2,3).",
    "why": "This targets the strongest logged near-witness. The proposed totals give 213 blue edges against the required 210, and the largest red clique has size eight. Two-run splits, overlapping three-site windows and periodic packets are variants of the same search. Skip orders covered by the logged insertion and four-contiguous-clique exclusions.",
    "compute": "Enumerate two-run splits and cuts before longer packet words. Use nondecreasing cyclic window anchors, with each label at its anchor or up to two sites ahead. Every clockwise blue step then advances at least three lifted sites, so four cannot sum to 11. Test red exactly by endpoint DP: for i<j set F=G=0 on blue edges; on red edges set F(i,j)=1+max({1}∪{G(k,j):i<k<j}) and G(i,j)=1+max({1}∪{F(i,k):i<k<j}). These are the low-first and high-first lengths. Row and column maxima give quadratic time per order.",
    "progress_signal": "A 28-letter word with both DP maxima at most eight is a counterexample. At (10,4), a distinct 31-vertex test inserts sites 2,4,7,10 once each into the seed with (A,B,C,D,E,F,G)=(1,3,5,6,8,9,0); these are not four cloned vertices."
  },
  {
    "idea": "Test the two reflection-symmetric Wagner templates at (12,3), starting with at most 6,600 concrete layouts.",
    "why": "This is the cheapest direct extension of a verified 24-vertex avoiding word. Blue differences {1,4,7} modulo eight forbid triangles. In a word U 2^c τ(reverse(U)), with τ(x)=4−x modulo eight, reversal preserves colors, so only one red orientation needs testing.",
    "compute": "Insert 5,6,7 in arbitrary order into 303030303, delete one of its five threes, and use the resulting U with c=5. There are at most 12·11·10·5 layouts before deduplication; each has 27 vertices, 138 blue edges and maximum blue degree 11. Run the endpoint DP. Next allow variable widths in those slots and in shuffles of 141414141 with 767, keeping 2|U|+c=27, at least 136 blue edges and maximum blue degree at most 11.",
    "progress_signal": "Publish U and c with low-first maximum at most 11. Symmetry certifies the reflected orientation. Exhaustion without a hit excludes only the specified templates, not (12,3)."
  },
  {
    "idea": "At (4,10), test height-11 two-list rank words, but use an unrestricted 28-vertex SAT instance to decide the pair.",
    "why": "The previous 500-word exclusion concerned height ten. Shuffling 0,…,10 with an increasing subsequence gives a different, blue-safe source of candidates. The unrestricted encoding also transfers directly from the checked (4,9) proof, so there is no need to exhaust every shuffle before trying it.",
    "compute": "For slots i<j of increasing rank, color the pair blue exactly when the longest increasing rank subsequence from i to j has fewer than ten vertices; all other pairs and slot interiors are red. A blue path on ten vertices forces its closing edge red. Allocate 28 vertices with at most three per rank and test both red orientations. For unrestricted SAT, leave all 378 edges free, forbid the red triples {il,jk,jl} and {il,jk,ik} on i<j<k<l, and forbid a blue edge closing an increasing blue path of exactly nine edges.",
    "progress_signal": "A model must have zero forbidden red triples and zero blue ten-perimeters. An independently checked unrestricted UNSAT proof instead establishes equality, since nine red triples already give the lower bound on 27 vertices."
  },
  {
    "idea": "At (7,5), search interleaved 19-site radius-three words. Start with one vertex per site and double sites {0,4,5,9,10,14,15,18}.",
    "why": "The proposed evenly spaced 27-vertex profile can be dropped: it has only 230 blue edges, below the peeling minimum of 231. The replacement has 233. The 19-site blue quotient has 114 edges; doubling eight sites adds 8·12 edges plus the blue pairs among those eight. Only five of their 28 pairs are red. No four consecutive sites carry more than six vertices.",
    "compute": "Place each copy of site s at an anchor in {s,s+1,s+2,s+3} modulo 19 and enumerate orders within anchors and cuts. Every blue perimeter step advances at least four lifted sites, so five cannot sum to 19. Test the red endpoint DP at order 27. This merges the arc and packet proposals; the radius-two, 14-site variant is worth testing only for interleavings not covered by the contiguous-site census.",
    "progress_signal": "An explicit anchored word with both red maxima at most six certifies a counterexample. A failed order rejects only that order; the 230-edge calculation, by contrast, rejects every order of the evenly spaced profile."
  },
  {
    "idea": "Use a finite transfer matrix for cyclic chains of ranked red blocks, beginning with a=5, b≥7.",
    "why": "This tests many cycle lengths for one preprocessing cost. It merges the shuffled four-site packets, height-comparison blocks and staggered forbidden equalities. A blue perimeter must take one vertex per block; nondecreasing boundary ranks force all ranks equal, and forbidding each rank's equality at some boundary rules that out.",
    "compute": "Start with b−1 four-site packets and one three-site packet on 4b−1 sites, red at distance at most three. There are only 340 nonempty ordinary packet words of length at most four. Use exact adjacent-pair red-path tests as transfer entries and test the first two and last two blocks together with the closing interface intact. These windows suffice: after a traversal uses a non-closing red edge, its remaining vertices are trapped between that edge's endpoints in one block or an adjacent pair. Max-plus powering gives the maximum avoiding order; the same test works with boundary-specific matrices for staggered equalities.",
    "progress_signal": "A maximum of at least 4b−2 yields a backtrackable word: restrict to exactly 4b−2 vertices and verify both red maxima are at most four. A smaller maximum is an exact exclusion for that packet family and b."
  },
  {
    "idea": "Merge the 11-site Andrásfai proposals into one triangle-free quotient search, varying the order rather than the blue graph.",
    "why": "Blue differences ±4,±5 modulo 11 forbid triangles in every order. Start with the small three-periodic-packet templates near the (11,3) witness. For balanced split runs, (54,3) on 132 vertices is a sharper first target than (89,3): two runs per site suffice to test a new family, and its 3,168 blue edges clear the required 3,160.",
    "compute": "At (54,3), split 12 copies of each residue across two runs; try shuffles of two cyclic lists before arbitrary run orders. For a fixed template choose occupancies totaling a and let I_i be the interval of selected zero-based ranks in occupied run i. A red traversal exists exactly when every blue run pair has I_i+I_j disjoint from {a−1,a} for the forward test, or from {a−2,a−1} for the reflected test. Use these integer tests for large weights and endpoint DP for explicit words. The same quotient covers three-run splits and alternating neighbor packets at a=22s+1 with 5s copies per site.",
    "progress_signal": "Return the ordered runs and weights with both rank tests infeasible, or an expanded word with red maximum below a. At s=3 on the balanced a=22s+1 ray, the peeling bound is met exactly, so any lost deletion capacity rejects an order immediately."
  },
  {
    "idea": "Keep the deleted-rectangle triangle-free quotient as a separate, higher-cost search at (31,3) on 75 vertices.",
    "why": "It is a different blue graph from the Wagner and Andrásfai quotients. It has 1,037 blue edges against a required 1,035, independent of order. The two-edge slack gives a cheap peeling rejection before searching many split-run permutations.",
    "compute": "Use shores L0,…,L3 and R0,…,R3, blue across shores except Li–Ri for i=1,2,3. Join Xi in blue to Li and Ri, and add blue X1–X2 and X2–X3; all other edges are red. Give L3,R3,X3 size one and the other classes size nine. Each Xi sees a deleted rectangle, and adjacent X classes have disjoint shore neighborhoods, so there is no blue triangle. Try one run per class first, then split the size-nine classes into up to five runs and apply the exact rank tests.",
    "progress_signal": "A 75-vertex run list with both red maxima at most 30 is sufficient. Scale the class sizes by t and test a=30t+1 only for promising orders; failure at t=1 does not exclude larger scales."
  }
]
