{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. Rank seven with denominator three is the next tractable gap: there are only 3^15−1 nonzero interior residue patterns before symmetry, and one exact calculation can exclude infinitely many boundaries.",
  "hypothesis": {
    "idea": "Test whether a rank-seven hive polytope with exactly three integral hives can have a vertex of exact denominator three.",
    "why": "Write the vertex as H/3, with H integral and its boundary divisible by three. Let RH be its vector of rhombus slacks. For another lift H′ in the same residue pattern with RH′ ≥ RH componentwise, translation by (H′−H)/3 injects the integral hives at the first boundary into those at the second. Also, every rhombus tight at H′ is tight at H. Thus four integral hives, or deficient tight-row rank, exclude the entire upper set.",
    "compute": "For each nonzero residue pattern r with zero boundary, discard it if the rhombi satisfying Rr=0 mod 3 have rank below 15 on the interior coordinates over Q. For survivors, use integer feasibility to find lifts outside previously excluded upper sets, minimizing total slack. Check exact tight rank and enumerate base hives up to four. For a fractional vertex with exactly three noncollinear base hives, output the triple and all three hives: H is an eleventh hive at M=3, distinct from their ten triple sums because H/3 is outside their triangle. If the three are collinear, do not claim a counterexample from fractionality alone; compute the stretching polynomial and seek an explicit M whose count misses both formulas."
  }
}
