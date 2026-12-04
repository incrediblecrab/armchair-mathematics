{
  "action": "deepen",
  "direction": "notP",
  "reason": "Target W=19/2, the first half-integral packing mass above 9. An odd cycle can supply the extra half unit without producing a tenth disjoint block, so the ordinary cap-three exclusion does not rule this out.",
  "hypothesis": {
    "idea": "Use h sensitive singletons, p disjoint sensitive pairs, and t disjoint triangles in which all three pairs are sensitive at zero. Give each triangle edge weight 1/2 and each other block weight 1. Search profiles with 2h+2p+3t=19 and h≤3.",
    "why": "Every coordinate has load one. A labeling with weighted sensitivity L<√(19/2) would therefore refute P by the verified fractional criterion. The smallest profiles have only 16 coordinates.",
    "compute": "First impose permutation symmetry within each pair and triangle, but not between groups. Encode labels by group Hamming weights; at weight j in a group of size k, upward and downward flips have multiplicities k−j and j. Fix u(0)=1 and enumerate the exact intervals of r=u(1)>0 cut out by a+br<√(19/2) at rejecting inputs and a+br<r√(19/2) at accepting inputs, where a,b count sensitive zero and one bits. Solve the resulting Boolean constraints. Extract and check any witness in Lean; if a profile is infeasible, drop the within-group symmetry before excluding it."
  }
}
