{
  "action": "team",
  "reason": "No counterexample is known. A ninth corank in affine G₂ is within reach, but two independent searches can test what that calculation cannot: starts excluded by the affine C₂ descent filter, and interactions between two affine G₂ parabolics.",
  "hypothesis": {
    "idea": "Test for an undetected positive point in three regimes with J empty: affine G₂ at corank nine, unrestricted affine C₂, and the rank-four Coxeter chain [3,6,3].",
    "why": "The [3,6,3] chain has two affine G₂ parabolics sharing the 6-edge. Full-support tops are the first place their interaction can change the reflection star. In C₂, the earlier extension search required an old detector, so it could not find a failure arising from a newly positive point above the start.",
    "compute": "In G₂, complete the marked corank-eight seeds by adjoining all regular lower covers of positive corank-seven points to the 1,120 known starts. Refine to depth nine and count every upward edge, including a possible edge to w. Independently enumerate all affine C₂ tops through length 32 and all full-support [3,6,3] tops through length 14, at every corank. For each finite interval, obtain all downward reflection edges by deleting each position of a reduced word for each vertex and reducing the result. Propagate positivity down covers, but test detection against the full reflection star. Return a candidate only with reduced words for x,z,w, exact q_w(z)>0, and upward-neighbor counts certifying zero defect at x and at every upward neighbor."
  }
}
