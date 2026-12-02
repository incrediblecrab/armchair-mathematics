{
  "action": "team",
  "reason": "The projective and paving sweeps leave three distinct mechanisms untested: deleting the gluing point of a parallel connection, adding points on two flats with hidden intersection, and dualizing an irregular line arrangement. Test these before extending the grids that already have root separators.",
  "hypothesis": {
    "idea": "A first failure may occur when flat intervals of the same rank have very different structures. Target ranks 5–8, where the gamma polynomial is at most cubic and a root collision is cheap to detect exactly.",
    "why": "The first two constructions let us vary the interaction between flats while controlling the pieces. The third is an independent search that does not assume symmetry or representability.",
    "compute": "1. Form pointed 2-sums of projective geometries with uniform or projective factors of unequal size. For X=X1∪X2 use r(X)=r1(X1)+r2(X2)−1 if both Xi span the gluing point, and omit the subtraction otherwise. 2. In U(r,n), add a and b generic points by principal extension on incomparable flats F and J. Prioritize |F∪J|>r, where the modular defect is positive; vary the overlap and let one population grow with the other fixed. Aggregate by the four membership classes of F,J and the two new classes. 3. Enumerate duals of simple rank-3 matroids on 10 points, then 11 as budget permits, encoding lines of size at least three as blocks meeting pairwise in at most one point. In every arm compute G exactly from CH*=A. Test the actual degree by discriminant or square-free Sturm count; independently verify any failure by unaggregated incidence inversion and report the explicit matroid, polynomial, and certificate."
  }
}
