{
  "action": "deepen",
  "reason": "The corank-three exclusion assumes simplicity. On 15 elements, two 12-element lines can coexist if they share a 9-element parallel class. This gives a realizable test of the regime suggested by the nonreal roots of Q₁₂, without assuming Q₁₂ is the polynomial of that matroid.",
  "hypothesis": {
    "idea": "Test M=N* where N has a large parallel class at the center of a pencil. Start with two four-point lines meeting at p, then replace p by nine parallel copies. This gives an explicit rank-12 candidate M.",
    "why": "The two lines now share nine elements, so the previous longest-line bound does not apply. Simplifying N before dualizing would discard the series extensions whose effect is being tested.",
    "compute": "First compute the candidate directly. For each subset S, keep F=E\\S as a dual flat exactly when r_N(S−e)=r_N(S) for every e in S, and assign rank |F|−3+r_N(S). Apply the defining kernel inversion and count the real roots of the squarefree part of H* by exact Sturm variations. Then sweep all 15-element pencils with center multiplicity m and private branch sizes forming a partition of 15−m into at least two parts; take all cross-branch lines to be two-point lines in the simplification. Extend the closest cases in m and branch size, using branch symmetries for larger instances."
  }
}
