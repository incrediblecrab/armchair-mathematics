{
  "action": "deepen",
  "reason": "Test duals of paving matroids. The rank-seven paving certificate does not cover their matroid duals, and an exact reduction makes it cheap to search many circuit-size distributions before constructing individual lattices.",
  "hypothesis": {
    "idea": "A rank-r matroid dual to a paving matroid, with exceptional circuits of several different sizes, may have a non-real-rooted gamma polynomial. Start with ranks 9–16.",
    "why": "For a rank-s paving matroid, the first s−1 elements of a permutation span a unique hyperplane. The last rank gain occurs at the first element outside it. Thus permutation rank-sequence counts are the uniform counts plus one correction per hyperplane of size at least s. Duality reverses and complements each rank sequence; flag counts, and hence gamma coefficients, are linear in the resulting counts.",
    "compute": "Set n=r+s. Choose exceptional circuits C of sizes 2 through r with |C∪D|≥r+2 for distinct C,D. Their complements are valid paving hyperplanes; the dual's bases are exactly the r-subsets containing no C. Precompute G₀ for U_{r,n} and G_c for the rank-r truncation of U_{c−1,c}⊕U_{n−c,n−c}. For a histogram m_c the exact gamma polynomial is G₀+Σ_c m_c(G_c−G₀). Screen mixed histograms by exact square-free Sturm counts, prioritizing those near a root collision. For any failure, realize the histogram by explicit circuits satisfying the union bound, then independently recompute H* by the interval recurrence and certify its root count. An unrealizable histogram is not a counterexample."
  }
}
