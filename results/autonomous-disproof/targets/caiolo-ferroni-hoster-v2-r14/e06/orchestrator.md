{
  "action": "deepen",
  "reason": "Search duals of simple rank-3 matroids. Their ranks grow with the number of points, yet at fixed size the entire dual Chow polynomial can be recovered from the line-size histogram. This makes an exact high-rank search possible without enumerating high-rank lattices.",
  "hypothesis": {
    "idea": "Test whether one long line together with a dense packing of shorter lines can destroy real-rootedness in the dual. Use actual block packings: distinct blocks meet in at most one point, and uncovered pairs are two-point lines.",
    "why": "Let G₀ be Γ for the dual of U₃,ₙ and Gₖ the analogous polynomial when the only long line has k points. If hₖ counts k-point lines, the predicted exact formula is G=G₀+Σₖ≥₃ hₖ(Gₖ−G₀). Indeed, a dual flat is the complement of a cyclic set C. Its cyclic status or rank differs from the uniform case only when C contains a collinear triple and has at most one point outside that line. Two nested exceptional sets must identify the same line: the larger set's line contains at least two points of the smaller triple. Thus each flag correction belongs to just one line.",
    "compute": "Establish the identity flag by flag. Tabulate Gₖ exactly for n=10,…,40 by grouping subsets by their counts on and off the distinguished line. Search realizable mixed-size packings with exact Sturm counts. For any failure, retain the explicit blocks and independently verify H* by signed reversed-kernel inversion; a histogram satisfying only the pair-count bound is not a hit."
  }
}
