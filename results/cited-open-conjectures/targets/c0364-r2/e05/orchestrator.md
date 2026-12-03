{
  "action": "deepen",
  "reason": "A rank-seven counterexample cannot lie on a genuine Horn facet: there the coefficient factors at every scale into lower-rank coefficients. At scale one the factors must be 3 and 1, so the rank-six result and Fulton’s theorem settle that case. Search the strict-Horn region without enumerating rank-seven hive rays.",
  "hypothesis": {
    "idea": "A minimal rank-seven counterexample has repeated-part patterns for which the hive fiber has dimension at least three, or dimension two with an interior integer hive. Test these patterns using a boundary-semigroup sieve.",
    "why": "For a fixed pattern of equal adjacent parts, with all genuine Horn inequalities strict, the boundary lies in the relative interior of one cone face, so the fiber dimension is constant. If a boundary b has four integer hives, every b+s with feasible integral boundary s has at least four: add one integer hive for s to each of the four. One exact count can therefore eliminate infinitely many boundaries.",
    "compute": "Normalize determinant shifts and compute fiber dimensions by exact LP, prioritizing dimension three. On each target face, take the least-size integral boundary b not yet excluded. In dimension two also require an integral hive with slack at least one on every rhombus not identically tight on the fiber. Enumerate the hives at b; whenever four are found, exclude b+S, where S is the saturated LR boundary semigroup, testing differences by Horn inequalities. If exactly three are found, return the partitions and their exhaustive base count, together with four affinely independent rational feasible hives in dimension at least three, or the interior integer hive in dimension two. The latter certifies L(2)≥7 by reciprocity."
  }
}
