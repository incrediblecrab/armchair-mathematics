{
  "action": "extremes",
  "reason": "Test high-rank duals where a few long lines compete with many short lines. Unlike relaxing equal-sized circuit-hyperplanes, these changes give two distinct polynomial corrections. Both can be varied independently without enumerating a large lattice.",
  "hypothesis": {
    "idea": "Take an m-row strip in the affine plane over F_q, with 3 ≤ m < q. Retain h of its m horizontal lines (size q) and k of its q² nonhorizontal lines (size m), and make each uncovered pair a two-point line. This defines a simple rank-3 matroid; its dual has rank mq−3. Start with m=3 and increasing prime q, where the line sizes are most unequal, then increase m.",
    "why": "For fixed n=mq, let G₀ be the dual gamma polynomial for the uniform rank-3 matroid and Gₗ the one for a single long line of size l. The strip gives exactly G₀+h(G_q−G₀)+k(G_m−G₀). Indeed, a dual flat is the complement of a cyclic set C. Relative to uniform, its flat status or rank can change only if C contains at least three points of one retained line and at most one point outside it. Nested changed sets cannot belong to distinct lines, since those lines would share at least two points. Thus corrections add flag by flag, and hence in G.",
    "compute": "Compute each single-line polynomial by kernel inversion, grouping subsets by counts on and off the line; the primal subset rank is min(3,min(2,i)+j). Test the four corner polynomials for common rational sign separators, which certify the entire (h,k) rectangle when they exist. If that test fails, use exact squarefree Sturm counts at integer parameters rather than treating loss of a separator as a counterexample. Verify any failing parameter from the kernel on an explicitly listed choice of lines."
  }
}
