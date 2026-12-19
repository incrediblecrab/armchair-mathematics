{
  "action": "extremes",
  "reason": "Search for a hive polytope of dimension at least three with exactly three integer hives. That would rule out both proposed polynomials without guessing a vertex denominator. The search can be finite on each boundary cone without imposing an arbitrary bound on partition size.",
  "hypothesis": {
    "idea": "Test ranks 6 and 7 with at most two nonzero adjacent gaps in each partition. These patterns keep the boundary search small while allowing higher-dimensional hive fibers.",
    "why": "Hive-fiber dimension is constant on the relative interior of each face of the feasible boundary cone. Triangulate that cone using primitive integral boundary rays. In the relative interior of each simplicial cell, subtract ray multiples until every ray coefficient lies in (0,1]. This preserves fiber dimension and cannot increase the LR count: adding back an integral ray hive injects the smaller fiber's integer hives into the original one. By the known stretching results for coefficients one and two, a fiber of dimension at least three cannot have either count. Thus any count-three witness in this regime reduces to another in a finite parallelepiped.",
    "compute": "Normalize determinant shifts and enumerate integral boundaries in the half-open parallelepipeds, including lower-dimensional cells. Compute fiber dimension once per cell from forced rhombus equalities; discard cells of dimension below three. At each remaining boundary, enumerate base LR tableaux only until the fourth. For an exact count of three, retain the triple and compute exact stretched counts at successive M starting at 2 until one lies outside both predictions; termination follows from stretching degree at least three."
  }
}
