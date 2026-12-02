{
  "action": "deepen",
  "reason": "The corank-three search tested three prescribed long lines. The incidence recurrence can cover every simple rank-three seed at fixed ground-set size by optimizing over line counts instead of enumerating matroids.",
  "hypothesis": {
    "idea": "Test whether unequal long lines in a simple rank-three matroid N can make the dual Chow polynomial of N* lose real-rootedness. Start with ground-set sizes n=8 through 40.",
    "why": "Let h_l count lines of size l. For k≥4, the number of spanning cyclic k-subsets is binom(n,k) − sum_l h_l[binom(l,k)+(n−l)binom(l,k−1)]: a noncollinear k-set with a coloop has exactly one coloop, since two candidate lines would share at least two points. A collinear cyclic k-set, k≥3, lies on a unique line, and its contraction type depends only on k and that line's size. Thus the incidence recurrence makes H* affine in the entire line histogram.",
    "compute": "Derive the histogram coefficients exactly, then use rational linear optimization to bound signed gamma evaluations at common separators. Stratify by largest line L: every other line meets it at most once, so an l-line consumes at least binom(l−1,2) pairs outside L. Positive minima at all separators certify the whole feasible class for that n. If a bound fails, target the extremal histograms by packing edge-disjoint cliques on n labeled points; take uncovered pairs as two-point lines. A failed bound is not a hit. For any realized candidate, recompute H* directly from its flats and report the labeled lines, exact polynomial, square-free degree, and whole-line Sturm count."
  }
}
