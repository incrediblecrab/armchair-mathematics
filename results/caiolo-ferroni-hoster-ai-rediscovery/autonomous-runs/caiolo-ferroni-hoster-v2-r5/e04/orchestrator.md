{
  "action": "deepen",
  "reason": "The last round excluded two rank-5 families but did not settle duals of paving matroids. For that class, a packing constraint turns the search over flat lattices into a common-interlacing test with at most r polynomials per rank and ground-set size.",
  "hypothesis": {
    "idea": "For fixed n and r, the gamma polynomials of rank-r duals of loopless, coloopless paving matroids lie in an explicit convex hull whose vertices may have a common interlacer.",
    "why": "Let C_i be complements of the large hyperplanes of the primal paving matroid. Distinct C_i satisfy |C_i∪C_j|≥r+2, so an (r−1)-set misses at most one element of at most one C_i. Write G_0 for the uniform gamma polynomial and G_c for the dual-paving case with just one exceptional set of size c. The predicted flag correction is additive: G=G_0+Σ_c m_c(G_c−G_0), where m_c counts the C_i of size c. To verify this flag by flag, split on the largest proper flat: if its size is at most r−1, at most one exception is within one element of it; if its size is r, it must contain an exception and cannot be within one element of another.",
    "compute": "Verify additivity, then compute each G_c exactly by grouping subsets by (|A∩C|,|A∖C|). Let w_c=[binom(n−c,r−1−c)+c·binom(n−c,r−c)]/binom(n,r−1), taking invalid binomials as zero. The disjointness bound Σ_c m_c w_c≤1 makes G a convex combination of G_0 and Q_c=G_0+(G_c−G_0)/w_c. Test these vertices for negative roots and common interlacing, starting at r=7,9,11. A failed vertex or interlacing test is not a counterexample: use it to target explicit set systems satisfying the union bound, then verify any failing matroid by direct kernel inversion and an exact Sturm count."
  }
}
