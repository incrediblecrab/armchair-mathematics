{
  "action": "deepen",
  "reason": "At (9,4), the explicit K_27 avoider is one vertex short. An unrestricted K_28 search can decide the pair without assuming that a counterexample resembles that seed.",
  "hypothesis": {
    "idea": "Test whether K_28 admits an avoider using interval ranks instead of enumerating millions of red-path constraints.",
    "why": "On [i,j], let L and R be the longest inward red traversals starting at j and i, respectively. A traversal from j either skips i or takes j→i first; the mirror rule holds from i. Thus bounding both ranks by 8 on every interval excludes exactly the two forbidden red orientations.",
    "compute": "Set singleton ranks to 1. For i<j impose L(i,j)≥L(i+1,j) and R(i,j)≥R(i,j−1). If ij is red, also impose L(i,j)≥1+R(i,j−1) and R(i,j)≥1+L(i+1,j). Cap all ranks at 8 and forbid all 20,475 blue quadruple perimeters. Split exhaustively on the first blue edge of (0,27,1,26,2,25,3,24,4), leaving all other edges unrestricted. For SAT, output the coloring mask and independently count both red orientations on all 6,906,900 nine-subsets and blue perimeters on all quadruples. For UNSAT, retain checked refutations for all eight branches; with the K_27 witness this establishes R=28 for this pair only."
  }
}
