[
  {
    "idea": "First test five deletions from the logged 32-letter (3,14) witness to obtain a 27-vertex (3,12) witness.",
    "why": "This is the cheapest test that could settle a parameter: there are only 201,376 deletion sets, red triangle-freeness is inherited, and the logged upper bound is 28. No counterexample is currently certified.",
    "compute": "Find a left-starting blue AP12 by the interval DP. If one exists, branch only on deleting one of its 12 vertices: every successful deletion set must hit it. Stop at depth five; if the path disappears earlier, pad to five deletions.",
    "progress_signal": "A surviving 27-letter word with zero blue AP12 certifies equality, not a disproof. Exhausting the deletions excludes only these subwords; it does not prove R<28."
  },
  {
    "idea": "At (6,6), reweight the logged 27-vertex witness by cyclic runs of blue twins, allowing either direction and any cut.",
    "why": "Red MC6 avoidance is automatic: two selected twins give a blue cyclically consecutive edge, and six distinct types project to the seed. This subsumes deleting two vertices and doubling three without limiting the search to that edit pattern.",
    "compute": "For each direction and cut type, give each type weight 0 through 5, totalling 28, and split the cut type between the first and last slots. For every nondecreasing six-slot tuple whose edges af,bf,be,ce,cd are blue, require at least one used slot to have capacity below its multiplicity in the tuple.",
    "progress_signal": "A feasible capacity vector, direction and cut specify the entire colouring. Expand it and verify zero red MC6 and zero blue AP6 on all 376,740 sextuples; this proves R>28."
  },
  {
    "idea": "At (8,5), test the 36 eight-block profiles on 30 vertices before searching unrestricted colourings.",
    "why": "Eight consecutive blue cliques of size at most four have total deficit two from size four. A red increasing eight-path must visit every block, so its possible closing pairs are determined by seven small matrices.",
    "compute": "Choose consecutive-block red matrices, rejecting any adjacent two-block union with a blue AP5. Make a first-to-last pair blue exactly where the Boolean product is one; make all other nonconsecutive pairs red. With the two end matrices fixed, retain one chain per product: an AP5 spanning nonadjacent blocks must have extremes in blocks 1 and 8, and then all its vertices lie in blocks 1,2,7,8.",
    "progress_signal": "Seven matrices with zero blue AP5 on the 142,506 five-sets certify R>30: the product rule already excludes every red MC8. Exhaustion excludes only the block family."
  },
  {
    "idea": "At (6,6), rebuild two vertex stars around the witness, then enlarge to three stars if needed.",
    "why": "The two AP6s in the twin near-miss are blue cliques, so reordering alone cannot remove them. Deleting vertex 6 breaks both and permits repairs beyond the excluded single-insertion search.",
    "compute": "Delete 6, try both directions and every cyclic cut of the 26-vertex core, and discard cores already containing a blue AP6. Try all 378 placements of two fresh vertices with 53 free edges. The larger search deletes 6 and 14 and inserts three vertices with 78 free edges. On each sextuple require a blue edge among ab,bc,cd,de,ef,af and a red edge among af,bf,be,ce,cd.",
    "progress_signal": "A satisfying assignment expands to a 28-vertex edge list; independently recount both patterns. Two zero counts prove R>28. Failure of the two-star search is not failure of the three-star search."
  },
  {
    "idea": "Use one modulo-11 order search for (3,15), (3,18) and the seed-restricted (3,20) family. Colour differences 4,5,6,7 red.",
    "why": "Every template is triangle-free. At lengths 35, 43 and 48 respectively, the proposed graphs have 233, 355 and 444 red edges, exceeding the deletion minima by 2, 4 and 9. Their largest blue cliques have sizes 14, 17 and 19. Start at 35, where the deletion test is tightest.",
    "compute": "Unspecified weights are one. At 35, try heavy sets {0,2,4,6,8}, {0,1,4,6,8}, {2,3,6,7,10}, all weight six except for weight five at 0, 0, 10 respectively. At 43, try {0,1,4,5,8} or {0,2,4,6,8} with weight eight at 0,4 and seven elsewhere in the set; also try {0,2,4,6,8} all seven with weights two at 1,7. At 48, expand each digit d of the logged 24-word into a nonempty run of 2d, reaching eight of each heavy type, then insert 1,1,3,5,7,7,9,10. Prune by clique-plus-outsider ranks and deletion shortfall; block each witnessed AP type subsequence.",
    "progress_signal": "Publish a threshold-length word only if its exact left-starting AP count is zero. That word and the red difference rule certify a counterexample; exhausting one multiplicity vector says nothing about the others."
  },
  {
    "idea": "Use one exhaustive adjacent-neighbourhood reconstruction for (3,12) at N=27 and (3,13) at N=29,30.",
    "why": "Red saturation preserves avoidance. On some red edge the degree sum is at least 4e/N, since the edge-average is Σd²/e. At (3,12) this forces degrees (11,10) or (11,11), leaving five or six vertices outside the two neighbourhoods. At (3,13) the sum is at least 22 at N=29 and 23 at N=30, leaving at most seven. Unlike a template search, this covers every possible avoider after saturation.",
    "compute": "Enumerate triangle-free graphs on the remainder X. For each independent side enumerate multisets of independent X-neighbourhood masks, reserving an empty mask for its anchor. Across sides a pair is red exactly when its masks are disjoint: only X can supply a common red neighbour. Filter by degree, edge and clique bounds, then exhaust orders using the clique-rank test and left-starting AP DP.",
    "progress_signal": "A replayable exclusion at N=27 for (3,12), or N=29 for (3,13), disproves the conjecture downward. A verified (3,13) avoider at 30 disproves it upward. An avoider at 29 alone does neither."
  },
  {
    "idea": "At (6,6), search seven consecutive blue cliques, starting with sizes (4,4,4,4,4,4,4) and (3,5,4,4,4,5,3).",
    "why": "This changes interior edges without relying on the seed. A red increasing six-path uses six distinct blocks, so every step spans one or two blocks and its closing edge spans five or six.",
    "compute": "Choose the gap-one and gap-two red edges, with forward adjacency matrix A. Require a red path through all seven blocks. Make gaps three and four red, and make gap-five and gap-six pairs blue exactly where Boolean A^5 is one. Test the resulting colouring for blue AP6; broaden to all positive seven-part compositions of 28 with parts at most five.",
    "progress_signal": "Block sizes and short-edge matrices with zero blue AP6 certify R>28 because every red six-path has a blue closing edge. A negative result is restricted to seven consecutive cliques."
  },
  {
    "idea": "As an unrestricted fallback at (8,5), generate AP5-free colourings column by column at N=29 and extend survivors to 30.",
    "why": "The predecessor rule is exact, but the search is exponential. Mark b when an earlier column d has blue predecessors b<c. A new column e creates a left-starting AP5 precisely when it takes marked b and some a<b as blue predecessors, giving the path a,e,b,d,c.",
    "compute": "Choose a blue predecessor set S with no marked member other than possibly min(S); allow the empty set. Then mark every member except max(S) when S is nonempty. Track increasing red paths by start, endpoint and length in vertices. Reject exactly when a red eight-path has a red closing edge.",
    "progress_signal": "A verified survivor at 30 proves R>30; a replayable exhaustion at 29 proves R<30. Exclusion at 30 together with a 29-vertex witness instead proves equality."
  }
]
