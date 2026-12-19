{
  "action": "deepen",
  "reason": "Search from an integer hive rather than a fractional vertex. This gives a finite test at each rank, with no bound on partition sizes or vertex denominators, and detects both possible failures: dimension at least three, or dimension two with an interior integer hive.",
  "hypothesis": {
    "idea": "Test whether every rank-five hive with either anomalous geometry and at least three integer hives in its fiber must have a fourth. Start at rank five, then advance to rank six if excluded.",
    "why": "For anchor slacks s and zero-boundary slack matrix A, the tangent cone is K={u:(Au)_j≥0 whenever s_j=0}. The target is dim K≥3 or dim(K∩−K)≥2. In dimension two the latter means the anchor is relatively interior, so reciprocity gives L(2)=6+I≥7. In higher dimension the stretching degree already rules out both predictions.",
    "compute": "Use an exact integer solver to select a realizable anchor and two distinct nonzero feasible integer displacements. If its tangent cone misses the target, require some currently zero slack to become positive: shrinking the positive support cannot increase either dimension. Otherwise search for a fourth hive. If none exists, report the partitions, the three hives, and the exact tangent certificate. If one exists, let u₁,u₂,u₃ be the three nonzero displacements and set t_j=max(0,−(Au₁)_j,−(Au₂)_j,−(Au₃)_j). Exclude every s≥t: those same moves certify four hives throughout that region. There are finitely many support cuts, and Dickson’s lemma makes the threshold cuts finite because no later threshold can dominate an earlier one."
  }
}
