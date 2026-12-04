{
  "action": "deepen",
  "reason": "A Horn margin of one gives an exact decomposition that the seed search did not use: every integer hive has exactly one unit of slack among the rhombi certifying that margin. This targets shallow boundaries even when several margins are small at once.",
  "hypothesis": {
    "idea": "No remaining rank-eight class admits exactly three integer hives on a Horn-margin-one slice. Give this test 35 runs, starting with the unmatched gap class.",
    "why": "For a Horn facet, the puzzle identity writes its margin as a sum of nonnegative rhombus slacks. At margin one, choosing the unique slack equal to one partitions the integer hives into disjoint slices; all other slacks in that sum are zero. No off-facet factorization assumption is needed.",
    "compute": "Verify each puzzle identity in the actual boundary orientation after symmetry reduction. For each defect position j and k=1,2,3,4, project the integer system for k lexicographically ordered distinct hives in slice j onto the boundary variables. Combine these sets to find boundaries admitting at least three hives but not four across all slices. For any survivor, enumerate the three base hives and exhibit four affinely independent rational feasible hives to certify degree at least three. Record exclusions only for projections completed exactly."
  }
}
