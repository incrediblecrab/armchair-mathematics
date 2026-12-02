[
  {
    "idea": "Look for a profitable exchange out of an ear star: add several outsiders that force many of the same deletions.",
    "why": "The cost of adding outsiders is the size of their combined conflict neighborhood, not the sum of their individual costs. A majority rule on three chords makes the outsiders pairwise intersecting while leaving their intersections with surviving star members unrestricted.",
    "compute": "For n = 9, 10, 11, enumerate triangulations as internal-chord masks. Fix the ear e = (n−1,1) and its star S. Sweep pairwise noncrossing triples K consisting of two other ears and one chord of cyclic length 3. Let R contain every triangulation omitting e and containing at least two chords of K. Join U in R to T in S exactly when their masks are disjoint. Run bipartite maximum matching.",
    "progress_signal": "A matching that fails to saturate R yields, by alternating paths, an explicit X in R with |N(X)| < |X|. Report n, K, X and its exact neighborhood: deleting N(X) from S and adding X beats the star by exactly |X|−|N(X)|. A saturating matching rules out every exchange from that pool."
  },
  {
    "idea": "Search for a family whose intersections genuinely need the entire cycle of ears.",
    "why": "Theorem 2 rules out every proper subset of the ears. The paper gives a further necessary condition for a counterexample: for every i, some selected triangulation must contain both ears centered at i and i+2. This can prune the search without assuming rotational symmetry.",
    "compute": "For n = 10, 11, 12, index ears by their centers modulo n. Write C_k = binom(2k,k)/(k+1). The number containing every ear of B is C_(n−|B|−2) if B has no cyclically consecutive centers, and zero otherwise. Apply subset Möbius inversion to get the exact weight w(A) of each ear mask. Select nonempty positive-weight masks, forbid selecting disjoint masks, impose the distance-two condition for every i, and test integer feasibility at total weight at least C_(n−3)+1.",
    "progress_signal": "A certificate is n and the selected masks: verify every pair overlaps and sum their exact weights. They specify all triangulations with those exact ear masks. Certified infeasibility excludes ear-only counterexamples at that n, not counterexamples using longer chords."
  },
  {
    "idea": "Inflate one vertex of a small polygon so that unequal completion counts favor a previously suboptimal family.",
    "why": "Replacing a vertex by a boundary block preserves shared chords away from that vertex but changes the weights of base triangulations. Even splitting it into just two vertices gives a base triangulation one lift per neighbor of the split vertex, so an unweighted search can miss the relevant family.",
    "compute": "Take base size m = 7 or 8 and replace vertex 0 by b = 2, 4, 8 or 16 consecutive vertices, giving n = m−1+b. For each base triangulation U, retain the mask A(U) of chords not incident to 0. If 0 had d neighbors including its boundary neighbors, cutting along A(U) leaves one region to fill: a (b+d)-gon in which no new diagonal may join two old vertices. Count its fillings by integer interval DP. Find a maximum-weight pairwise-intersecting collection of nonempty retained masks; there are at most 132 masks to consider.",
    "progress_signal": "Report m, b, the selected masks and their filling counts. Pairwise mask overlap certifies intersection after inflation; a sum strictly above C_(n−3) certifies a counterexample. As an independent count check, all mask weights, including the empty mask, must sum to C_(n−2)."
  }
]
