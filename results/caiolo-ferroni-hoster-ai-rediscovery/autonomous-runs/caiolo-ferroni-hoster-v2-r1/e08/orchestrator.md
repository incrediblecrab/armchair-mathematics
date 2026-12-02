{
  "action": "deepen",
  "reason": "Affine quadratic level sets reach a sparse regime the density theorem misses. For example, the rank-5 columns (1,a,b,c,ab+c²) give exactly q³ points, below the threshold q³+q²+q+1. The same construction extends to higher rank without enumerating every flat.",
  "hypothesis": {
    "idea": "Test matroids with columns (1,u) for u in F_q^(r−1) satisfying f(u) in S, where f is a quadratic polynomial. One or two selected levels constrain line intersections throughout the lattice, unlike the earlier local plane extensions.",
    "why": "On each affine subspace W, the retained points are determined by the restriction f|W. Grouping restrictions by affine changes of coordinates in the domain gives exact flag counts for many choices of S from one incidence table.",
    "compute": "Start with ranks 5–10 and q=3,5,7, testing every nonempty proper S and every affine quadratic type. Tabulate hyperplane restriction counts by type. Compute all inclusion counts in the full affine lattice before pruning unspanned types: a positive-dimensional W is spanned exactly when its retained point count exceeds that of every hyperplane in W. Add the empty flat, compute G from flags, and compare the negative Sturm count of its squarefree part with its degree. For any deficit, give (q,r,f,S) and verify H* independently by kernel inversion."
  }
}
