{
  "action": "extremes",
  "reason": "Test whether hyperplanes of different sizes can drive a root collision in paving matroids. Fixing one largest hyperplane gives a small convex hull of gamma polynomials. A common separator certificate would cover every paving matroid with those parameters; failure would identify which hyperplane sizes to try mixing.",
  "hypothesis": {
    "idea": "Fix rank r, ground-set size n, and a largest hyperplane of size h. Test the extreme profiles consisting of that hyperplane and a fractional number of hyperplanes of just one other size j.",
    "why": "Every (r−1)-set lies in exactly one hyperplane. After reserving the size-h hyperplane, K = binom(n,r−1) − binom(h,r−1) such sets remain. Every other hyperplane has size j ≤ min(h,n+r−2−h), since two distinct hyperplanes intersect in at most r−2 elements. If b_j counts the remaining size-j hyperplanes, the weights b_j binom(j,r−1)/K sum to one. Flag counts are affine in the hyperplane counts: flags omitting rank r−1 are fixed, and each flag containing rank r−1 is counted inside its unique hyperplane. Thus the actual gamma polynomial is the same convex combination of the extreme polynomials.",
    "compute": "Start with 5≤r≤12 and r≤n≤60. For each h and each allowed j≥r−1, compute the exact flag polynomial for one size-h hyperplane plus K/binom(j,r−1) size-j hyperplanes. Test for common rational sign separators on the negative axis, with endpoint and degree checks. Where separators fail, test mixtures for an exact Sturm deficit before attempting realization. A fractional profile is not a counterexample: construct explicit hyperplane blocks with disjoint covered (r−1)-sets, fill uncovered sets as size-(r−1) hyperplanes, and recompute H* by kernel inversion."
  }
}
