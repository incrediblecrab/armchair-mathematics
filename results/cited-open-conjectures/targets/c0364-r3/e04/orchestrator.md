{
  "action": "deepen",
  "reason": "The 33,162 unresolved collinear triples have exact base counts. Computing the affine dimension of each LR polytope gives a decisive test: the stretching polynomial has degree exactly that dimension. Dimension one forces the linear branch; dimension two needs only the count at M=2; dimension at least three rules out both branches.",
  "hypothesis": {
    "idea": "Test whether every unresolved collinear triple has a one-dimensional LR polytope, or whether a fractional vertex gives one of them a higher dimension.",
    "why": "Three collinear tableaux certify a segment of lattice length two, but not that the whole polytope is that segment. At the middle tableau, the span of the feasible tangent cone detects every extra dimension, including directions feasible on only one side.",
    "compute": "Run all 33,162 cases, caching by tight-inequality pattern. At the middle tableau write the tangent cone as Eh=0, Ah≤0. Solve the exact LP maximizing Σzᵢ subject to Eh=0, Ah+z≤0, 0≤zᵢ≤1. Feasible directions can be added and scaled, so every slack that can be positive attains 1 simultaneously; the rows with zᵢ=0, together with E, give the affine dimension by nullity. For dimension one, certify the endpoints directly on the primitive lattice line. For dimension two, count C(2) exactly: C(0)=1, C(1)=3 and C(2)=6 certify the quadratic branch. For any exceptional degree-d case, recover C from exact counts at 0,…,d, select an M where both predictions fail, and retain the triple, its three base tableaux and an independently reproducible exact LR count at M."
  }
}
