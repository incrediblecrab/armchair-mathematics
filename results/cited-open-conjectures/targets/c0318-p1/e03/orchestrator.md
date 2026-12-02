{
  "action": "deepen",
  "reason": "The unrestricted 11-gon is the first unresolved case. Rotation reduces a fractional covering certificate to 442 equations without imposing any symmetry on the intersecting family.",
  "hypothesis": {
    "idea": "The 4,862 triangulations of the 11-gon admit an exact fractional cover of total weight 1,430 by blocks of pairwise chord-disjoint triangulations.",
    "why": "An intersecting family meets each block at most once. For a tight cover, every block of positive weight must contain each of the 11 ears exactly once: each fixed-ear star already has 1,430 members. This gives a concrete constraint for generating blocks.",
    "compute": "Enumerate the 442 rotation orbits of eight-chord masks. Generate candidate blocks B by branching on an uncovered ear and adding a mask containing it whose bitwise AND with every current member is zero; retain blocks covering all ears. Let m(O,B) count members of B in orbit O. Seek nonnegative rational weights w(B) satisfying sum_B m(O,B)w(B)=1 for every O. Output the positive-weight blocks and weights, then independently expand all 11 rotations and verify pairwise disjointness within blocks, unit coverage of every mask, and total weight 1,430. Failure to find a cover is inconclusive, not a counterexample."
  }
}
