{
  "action": "deepen",
  "reason": "The rank-seven sieve stopped at gap excess five, but its translation test has no gap bound. Use 30 runs to turn the known four-hive seeds into exact coverage tests for unresolved patterns of dimensions 7–13.",
  "hypothesis": {
    "idea": "Every strict boundary in each remaining pattern dominates a boundary with at least four integer hives. The dominated boundary need not itself be strict.",
    "why": "Let H(b) list the integral slacks of the homogeneous Horn and partition inequalities, with trace equality imposed separately. If H(b) ≥ H(s) coordinatewise, then b−s is a feasible integral boundary. Saturation supplies an integer hive for b−s; adding it to four distinct hives for s gives four for b. Dickson's lemma precludes an infinite sequence of new slack vectors in which none dominates an earlier one.",
    "compute": "Start with the known four-hive seeds and process patterns with the fewest nonredundant inequalities first. For each pattern, solve exactly for an integral strict boundary b subject to one disjunction per seed s: some slack H_i(b) ≤ H_i(s)−1. Infeasibility certifies the whole pattern at every gap size. Otherwise minimize total gap excess and enumerate hives at b, stopping at four. If four are found, add b as a seed and repeat. If exactly three are found, retain the explicit triple and all three hives, then exhibit four affinely independent rational feasible hives: they certify stretching degree at least three, excluding both proposed formulas."
  }
}
