{
  "action": "deepen",
  "reason": "The evidence through n=13 favors the conjecture. The 14-gon is the first unresolved case, and its rotation orbits are small enough to test blocks exactly without assuming the family is rotation-invariant.",
  "hypothesis": {
    "idea": "The 14-gon's 14,924 rotation orbits admit a partition into singletons and pairs such that each block's largest intersecting family is its fixed-ear star.",
    "why": "Such a partition bounds every intersecting family by the sum of the block maxima, exactly 58,786. Failure to find a partition is not a counterexample.",
    "compute": "For each orbit B, tabulate w_B(M), the largest pairwise-intersecting subfamily of each subset M. For a candidate pair A,B, enumerate intersecting subsets U of A, including the empty set. Its exact block maximum is max_U(|U| + w_B(M_U)), where M_U consists of masks in B meeting every mask in U. Keep pairs whose maximum equals their fixed-ear count, and seek a matching covering every non-tight singleton. Generate edges on demand, starting with the fan orbit. If successful, record the partition and independently verify every block. Claim a disproof only with 58,787 explicit distinct masks and an exact pairwise-intersection check."
  }
}
