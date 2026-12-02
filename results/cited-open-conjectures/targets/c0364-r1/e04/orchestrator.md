{
  "action": "deepen",
  "reason": "The unexamined rank-seven Horn-strict faces with hive dimension at least 10 are the first gap. Four integer hives at one boundary can exclude infinitely many boundaries, so test that coverage before enumerating more generators.",
  "hypothesis": {
    "idea": "Every integral boundary on the remaining faces dominates a boundary with four distinct integer hives.",
    "why": "Let L range over the integral Horn, dominance, and nonnegativity inequalities. For size-compatible boundaries a and b, the difference b−a is feasible exactly when L(b)≥L(a) for every L. Saturation then supplies an integer hive at b−a; adding it to four distinct hives at a proves c(b)≥4.",
    "compute": "Seed the search with verified four-hive boundaries, including zero-padded lower-rank examples. On each remaining face, solve for an integral b subject to the face constraints and, for each seed a, the disjunction L(b)≤L(a)−1 for at least one L. Infeasibility certifies coverage without a size cutoff. Otherwise take a smallest uncovered b and enumerate its LR tableaux until four are found or the count is exhausted. Add each four-hive witness as a seed across all faces. If the exact count is three, certify dimension at least three with four affinely independent rational hives and compute a stretch that differs from both formulas."
  }
}
