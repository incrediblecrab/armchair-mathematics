[
  {
    "idea": "Look for an ear-intersecting family that needs every ear of the cycle.",
    "why": "Theorem 2 rules out a counterexample if even one ear can be discarded. The paper gives a further necessary condition: for every i, some selected triangulation must contain both ears e_i and e_(i+2). This prunes the search without excluding a counterexample.",
    "compute": "For n=10 through 13, enumerate cyclically nonadjacent ear masks A. Write C_k=binom(2k,k)/(k+1). The exact weight of A is the sum of (-1)^(|B|-|A|) C_(n-|B|-2) over cyclically nonadjacent supersets B of A. Select positive-weight masks with binary variables, forbid selecting disjoint masks, and require a selected mask containing each pair {e_i,e_(i+2)}. Test feasibility at total weight at least C_(n-3)+1.",
    "progress_signal": "A certificate is n, the selected masks, and their exact weight sum. As a cross-check, every ear must occur as the sole common ear of two selected masks; otherwise Theorem 2 applies."
  },
  {
    "idea": "Look for a profitable exchange out of an ear star: several outsiders may cost fewer star members collectively than they gain.",
    "why": "Outsiders containing at least two of three designated chords are automatically intersecting. Against the retained star members, however, they can use any common chord. This tests mixed intersections without assuming all outsiders share a second fixed chord.",
    "compute": "For n=9 through 11, enumerate triangulations as chord bitsets. Fix the star S at (0,2). Enumerate pairwise noncrossing triples of other chords of cyclic lengths 2 or 3, requiring a length-3 chord and at least one chord crossing (0,2). Let G be the outsiders containing at least two triple members. Join G to S exactly when the two bitsets are disjoint. Compute a maximum bipartite matching; an improving exchange exists exactly when it fails to saturate G.",
    "progress_signal": "A failed saturation yields an explicit subset X of G with |X|>|N(X)|. Recompute its full neighborhood by bitset tests: X together with S minus N(X) beats the star by exactly |X|-|N(X)|. Saturation rules out every exchange for that triple, not just single additions."
  },
  {
    "idea": "Look for a mixed-chord pattern on seven marked vertices that overtakes the star only after boundary gaps are enlarged.",
    "why": "Inserting vertices changes how many triangulations realize each pattern without changing which patterns intersect. This reaches much larger polygons than direct enumeration and tests whether unequal completion counts favor a family with no common chord.",
    "compute": "Take n=7+a+b and mark vertices 0,1,2,3,4+a,5+a,6+a, with a,b independently in {0,1,2,4,8,16,32}. Let D be the 14 internal diagonals of the marked heptagon; do not require its sides to be present. There are only 197 noncrossing masks S, including the empty mask. Count completions containing S by multiplying C_(r-2) over the r-sided regions S cuts out of the full n-gon. Subtract strict-superset weights in descending mask size to get exact trace weights. Enumerate maximal pairwise-intersecting collections of nonempty masks once and rescore them for every gap pair.",
    "progress_signal": "Track the best collection with no common marked chord and its exact gap from C_(n-3). A positive gap certifies a counterexample via (a,b), the mask collection, and its weight sum; the family consists of all triangulations whose exact D-trace is listed."
  }
]
