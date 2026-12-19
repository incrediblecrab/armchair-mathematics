{
  "action": "deepen",
  "reason": "Scale 15 is a complete test for the unresolved noncollinear rank-seven case: a counterexample exists in this class if and only if one has at least 137 hives at scale 15. This removes the need to guess a fractional vertex denominator or bound the partition sizes.",
  "hypothesis": {
    "idea": "Search for a fourth type of scaled hive: one that is not among the 136 sums of 15 base hives drawn from three noncollinear hives A, B, C.",
    "why": "The triangle T=conv(A,B,C) contains no other lattice points, so it is unimodular in its affine lattice by Pick's theorem. Its lattice points at each scale are exactly the base sums. The stretching polynomial has degree at most 15, the number of internal hive coordinates. If it differs from the triangular law, it must differ at some m≤15 because the two agree at 0. An extra hive X at that scale lies outside mT. Choose a linear functional separating X from mT and a vertex V maximizing it on T. Then X+(15−m)V is a feasible hive outside 15T.",
    "compute": "Use integer linear constraints for lex-ordered hives A<B<C at boundary b and a hive Y at 15b. Require 2B≠A+C (with exactly three base hives this excludes precisely the collinear case), and Y≠(15−i−j)A+iB+jC for all i,j≥0 with i+j≤15. Enforce the base count by exact enumeration on each candidate: if A+w is a fourth hive, add the reusable cut that A+w must be infeasible or equal B or C. For a surviving boundary, report the partitions, the three base hives, and the exact stretched count at the first failing scale."
  }
}
