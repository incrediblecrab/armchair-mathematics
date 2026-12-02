{
  "action": "synth",
  "reason": "The primal- and dual-paving searches tested opposite boundaries of the same family. Elementary split matroids allow both the rank and the nullity of each exceptional set to exceed one, and allow several types in one matroid. The earlier packing argument extends to this untested interior.",
  "hypothesis": {
    "idea": "Start with U_{r,n} and impose basis constraints |B∩H_i|≤k_i, with |H_i∩H_j|≤k_i+k_j−r for i≠j. Target mixed families containing blocks with 2≤k_i≤r−2 and |H_i|−k_i≥2.",
    "why": "Write G₀ for the uniform gamma polynomial and G_i for the single-constraint polynomial. Then G=G₀+Σ_i(G_i−G₀): a permutation prefix can have a rank deficit from constraint i only if its first r elements violate i, and those r elements cannot violate two constraints. Thus permutation rank-sequence counts add by single-constraint corrections; flag counts are linear in those counts. Moreover, the (r−1)-sets meeting H_i in at least k_i elements are disjoint across i. If w_i is their fraction, G is therefore a convex combination of G₀ and Q_i=G₀+(G_i−G₀)/w_i.",
    "compute": "Compute each G_i by grouping flats by their sizes inside and outside H_i; the single-constraint matroid is the rank-r truncation of U_{k_i,|H_i|} plus n−|H_i| coloops. Test the earlier Eulerian interlacer on all interior vertex types Q_i, starting at odd ranks 5–15. Where signs fail, prioritize realizable block packings with large total weight on the offending types. A failed vertex test is not a counterexample: require an explicit block list, recompute H* by kernel inversion, and certify the root deficit by exact squarefree Sturm counts."
  }
}
