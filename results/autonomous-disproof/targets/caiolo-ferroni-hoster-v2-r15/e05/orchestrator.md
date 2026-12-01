{
  "action": "deepen",
  "reason": "Search at high rank but fixed corank three. Here the dual Chow polynomial is linear in the line-size counts of a rank-three matroid. This makes it possible to test mixtures efficiently and to realize them by explicit block packings, rather than treating an arbitrary polynomial mixture as a matroid.",
  "hypothesis": {
    "idea": "Take M=N* where N is a simple rank-three matroid on n points with both long lines and many short lines. Search across line-size distributions, including nonrepresentable configurations, starting at n=12 where M has rank 9.",
    "why": "If h_s counts the s-point lines of N, its maximal flat chains with successive size increments (1,s−1,n−s) number s h_s. This catenary data determines the permutation rank-sequence invariant linearly; duality reverses and complements each rank sequence. The flag counts of M, and hence its dual Chow polynomial, are linear in the resulting data. Thus only one correction polynomial per line size is needed at fixed n.",
    "compute": "For n=12 through 50, compute P₀ for (U_{3,n})* and P_s for the dual of the rank-three matroid with just one s-point line and all other lines of size two. Use the paper's incidence inversion, grouping subsets by counts inside and outside the marked line. Then H*_{N*}=P₀+Σ_{s≥3}h_s(P_s−P₀). Screen spectra under the pair budget Σ binom(s,2)h_s≤binom(n,2), prioritizing mixtures whose gamma polynomials lose real roots. For a failing spectrum, construct the indicated blocks with pairwise intersections of size at most one; uncovered pairs become two-point lines. Count a failure only after publishing the blocks and independently reproducing the polynomial by reduced-kernel inversion on their dual, with an exact squarefree Sturm certificate."
  }
}
