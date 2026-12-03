{
  "action": "deepen",
  "reason": "The orbit with relaxed gain 16555770 is the strongest lead. Its zero-gain proof applies to whole profiles; testing whether the proof lifts to individual sets can either rule out every partial-profile splice in that orbit or identify where to search.",
  "hypothesis": {
    "idea": "At (30,2,2), test partial-profile splices of the three products with intersection blocks X=[14], (X∖{1,2})∪{15,16}, and (X∖{3,4})∪{15,17}.",
    "why": "For sets of ranks k and l, conflict is exactly |F∩G|≤max(1,k+l−29). This gives a single integer constraint per edge for testing whether all edges of a profile triangle or odd cycle can be witnessed simultaneously.",
    "compute": "Start with the odd cycles and triangles used by the zero-gain dual certificate. For each cycle, assign nonnegative integer multiplicities to membership bit patterns in each cell, enforcing cell sizes, profile counts, and the intersection bound on every cycle edge. A feasible witness, averaged over cell permutations, proves that the sum of retained profile densities is at most floor(cycle length/2). Reoptimize with only verified inequalities. If the upper bound exceeds M=170532508, split off one marked coordinate from each of the 10- and 13-coordinate common cells and search the refined profiles for a compatible family of size at least M+1. Certify a win by listing the profiles, their exact total weight, and the minimum common-one and common-zero counts over all pairs including self-pairs; a failed lift alone is not a win."
  }
}
