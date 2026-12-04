{
  "action": "deepen",
  "reason": "The (10,5,40) seed misses avoidance on just one vertex set. The 38-vertex core exclusions rule out repairs confined to two vertices, but not a few edge changes spread across many vertices. The blue-edge lower bound makes that search concrete.",
  "hypothesis": {
    "idea": "The seed admits a repair that turns few red edges blue, with no restriction on which vertices the changes touch.",
    "why": "Let A be the red edges turned blue and D the blue edges turned red. Since the seed has 507 blue edges and avoidance requires at least 496, |D| ≤ |A|+11. Also, A must hit both seed paths on Q. For each e in A, every blue perimeter created by adding e alone forces D to hit one of its four old blue edges.",
    "compute": "Search with increasing caps on |A|, starting at 1. Encode all five-vertex perimeter constraints, including those using multiple additions, and the two seed-path constraints. For each candidate, use interval DP to extract a surviving red path in either orientation, add the clause requiring a blue edge on that path, and re-solve. Report the largest cap proved UNSAT, not a timeout as an exclusion. For a witness, output A and D relative to the explicit seed and independently compute the exact (I,R,C) counts."
  }
}
