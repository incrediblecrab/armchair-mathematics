{
  "action": "deepen",
  "reason": "Stratify the 46-point target by the quadrics through its residual set Y. Two independent quadrics already give a sharp obstruction at 35 points, and one quadric converts the problem into a smaller linkage calculation.",
  "hypothesis": {
    "idea": "Any residual Y of length at most 35 with |Y|−h_Y(4)≥5 inside a reduced four-cubic intersection in P⁴ must lie on no quadric.",
    "why": "If two quadrics through Y are coprime, extend them to a (2,2,3,3) intersection of length 36. Its residual to Y is nonempty, so linkage bounds |Y|−h_Y(4) by 5−1=4. If the quadrics share a linear factor, split Y into points on that hyperplane and points off it in a plane. Their deficiencies in degrees 4 and 3 are at most 4 and 1, respectively; attaining both requires full cubic intersections of 27 and 9 points, exceeding 35.",
    "compute": "Verify those bounds, then link Y in a (2,3,3,3) intersection using its one quadric. The residual D has length at least 19 and at least six independent quadrics. If three form a regular sequence, link again in a (2,2,2,3) intersection: the new residual E has length at most 5 but must satisfy length(E)−h_E(2)≥3, impossible since h_E(2)≥min(3,length(E)). Focus on the remaining case where the quadrics through D have height at most two. Keep D scheme-theoretic: the mixed intersection need not be reduced."
  }
}
