{
  "action": "deepen",
  "reason": "The last unresolved rank-seven midpoint class only needs a test for dimension at least three. A one-sided direction off the base edge is not enough: in dimension two all three base hives still lie on that edge, so reciprocity forces the quadratic law.",
  "hypothesis": {
    "idea": "In the remaining pivot class, every fiber of dimension at least three containing integral hives A−U, A, A+U also contains a fourth integral hive.",
    "why": "With the boundary fixed, a rank-seven hive has 15 internal coordinates. Its fiber has dimension at least three exactly when it contains a rational hive Q whose tight rhombus normals have rank at most 12: a relative-interior point attains the minimum tight rank. This tests the dangerous dimension directly.",
    "compute": "Search for integral A and nonzero U and rational Q with the same boundary. If 13 independent normals are tight at Q, add the valid clause that at least one of those rhombi must have positive slack at Q. For each surviving boundary, use exact integer feasibility to seek a fourth hive A+W. If found, require in future candidates that W equals ±U or A+W violates a rhombus. If none exists, retain the boundary, list its three base hives, and compute the first M whose exact count exceeds binom(M+2,2); dimension guarantees termination. If the search returns UNSAT, retain the replayable clauses and solver input."
  }
}
