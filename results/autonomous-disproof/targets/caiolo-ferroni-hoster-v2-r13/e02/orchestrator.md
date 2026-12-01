{
  "action": "extremes",
  "reason": "The equal-size paving tests did not address whether two hyperplane sizes can destroy root separation. A convex-hull test can screen every size profile at fixed rank and ground-set size before spending time constructing matroids.",
  "hypothesis": {
    "idea": "Search for paving matroids whose small and large hyperplanes contribute gamma polynomials without a common interlacer. Start at rank 7, but include ranks 9 and 11, where the gamma polynomial has degree 4 and 5.",
    "why": "In a rank-r paving matroid on n points, each (r−1)-subset lies in exactly one hyperplane. If m_s counts size-s hyperplanes, the weights w_s=m_s binom(s,r−1)/binom(n,r−1) sum to one. Proper flags avoiding rank r−1 have fixed counts; those meeting rank r−1 are counted additively inside hyperplanes. Thus G is exactly the weighted sum of formal polynomials G_s obtained by assigning all weight to size s. The G_s need not themselves come from matroids.",
    "compute": "Compute the G_s from flag counts and isolate their roots exactly. A common negative interlacing with positive leading coefficients clears the entire convex hull for that (r,n). Where separation fails, locate bad mixture weights, then target realizable profiles, including residual size-(r−1) hyperplanes. One explicit construction uses graphs of distinct degree-at-most-(r−2) polynomials over F_q, shortened individually to two chosen sizes: any two blocks meet in at most r−2 points, so uncovered (r−1)-subsets complete the hyperplane list. Count a hit only after specifying the blocks and independently rebuilding H* via QH*=A with an exact Sturm certificate."
  }
}
