{
  "action": "deepen",
  "reason": "Test overlapping principal extensions of a dense projective geometry. A row plane and a column line share a point, so adding points to either changes flags through their common span. This interaction is absent from both the disjoint-cap calculation and the global elongation.",
  "hypothesis": {
    "idea": "Index a basis of F_q^6 by a 2-by-3 grid. Start with all points of PG(5,q). In each of the two row spans and three column spans V_i, add n_i generic points, using algebraically independent coordinates over F_q in the indicated basis. This gives an explicit rank-six matroid for every multiplicity vector.",
    "why": "The projective core supplies dense intervals, while generic points on each support create sparse intervals. The five multiplicities can vary independently without changing the rank or losing the shared flats. Test asymmetric multiplicities rather than assuming equal row or column sizes.",
    "compute": "For a subset with rational span U and added-point counts c_i, the generic-vector rank formula is min_J(dim(U + sum_{i in J} V_i) + sum_{i not in J} c_i). Enumerate closed types (U,c) by rank augmentation; a flat contains every rational point of U. For fixed U contained in W, the number of lower flats of type (U,c) in an upper flat (W,d) is the product of binom(d_i,c_i). Use these weights in the defining incidence inversion. Start at q=2,3, caching multiplicity dependence in binomial form. Extract G=A+Bt+Ct² and search for B²−4AC<0. Verify any hit by an independent rank-selected flag sum and report q, all five multiplicities, and the exact discriminant."
  }
}
