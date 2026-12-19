{
  "action": "deepen",
  "reason": "Target the first unresolved case: 13 hits in 57 terms. A search over hit indices can exclude this case for every reduced step at once, rather than moving the step cutoff again.",
  "hypothesis": {
    "idea": "Every 13-element subset of {0,...,56} contains four indices whose rational square solutions either are constant or force the reduced step below the reported cutoff.",
    "why": "Four prescribed hits define a genus-one intersection of two quadrics with a known rational point (1:1:1:1). When its rank is provably zero, its rational points can be enumerated. For a primitive integral representative (x₁,...,x₄) of a nonconstant point, any primitive progression realizing it has q dividing gcd(x₂²−x₁²,x₃²−x₁²,x₄²−x₁²): the actual roots are m xᵢ, and gcd(m,q)=1. This bound survives translation and dilation of the index pattern.",
    "compute": "Search for 13 selected indices in 0,...,56 with 0 selected, initially forbidding four equally spaced hits. For each surviving set, test its four-index subsets, caching patterns up to translation, dilation and reflection. Forbid all copies of a pattern only after certified rank and torsion computations show that every nonconstant point has difference gcd at most 1,048,576. An independently checkable UNSAT certificate then excludes 13 hits in 57 terms using the reported cutoff. A surviving index set is only a lead; it still needs an explicit progression and exact square identities."
  }
}
