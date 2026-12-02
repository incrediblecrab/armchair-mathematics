{
  "action": "deepen",
  "reason": "The rank-five quadratic masks stayed real-rooted, but their gamma polynomials are only quadratic. Rank seven is the first cubic test. Orthogonal symmetry makes it possible to test the same geometric mechanism in much higher ranks without enumerating flats.",
  "hypothesis": {
    "idea": "Restrict PG(r−1,q), for odd q, to points [v] selected by the class of Q(v): zero, nonzero square, or nonsquare, for a nondegenerate quadratic form Q. Test each nonempty union of classes, starting with the singular points alone.",
    "why": "The singular-point restriction has lines containing 0, 1, 2, or q+1 selected points. Consequently some ambient subspaces disappear as flats while others survive with very different interval structures. This tests higher-rank root collisions outside the regime where every plane remains spanned.",
    "compute": "Index ambient subspaces by dimension, radical dimension, and discriminant of the nondegenerate quotient. Count hyperplanes by type; iterate these counts and divide by the number of complete flags in the intervening quotient to get all containment counts. Retain a subspace W exactly when its selected-point count exceeds that of every hyperplane of W. Use incidence double counting to obtain upper-flat counts, then compute H* from QH*=R. Sweep both ambient form types in ranks 7–32 at q=3,5,7,9,11. Compare the square-free gamma degree with its exact Sturm count on (−∞,0); for any deficit, report the form, mask, polynomial, and Sturm variations."
  }
}
