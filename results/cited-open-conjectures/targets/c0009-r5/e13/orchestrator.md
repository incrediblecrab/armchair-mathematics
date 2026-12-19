{
  "action": "deepen",
  "reason": "At (9,4), test whether an avoiding K28 can retain both red end cliques. The latest refutation and its reflection give an exhaustive split into just 55 cases, without fixing any interblock edges.",
  "hypothesis": {
    "idea": "Keep [0,6] and [21,27] red, but allow both five-vertex intervals [7,11] and [16,20] to change. Each must contain a blue edge.",
    "why": "The near-miss seed retains both ends. Earlier searches that kept either five-vertex interval red could not succeed, regardless of how the remaining edges were colored.",
    "compute": "List the ten edges of [7,11] lexicographically and list their reflections in the same order on [16,20]. Branch on the first blue edge in each list, forcing only earlier edges red. Reflection swaps the two indices, so test all 55 pairs i≤j. Use the exact interval SAT encoding; strengthen it with direct clauses for both path orientations on each end clique plus any two outside vertices. For a SAT result, publish the coloring and independently verify (F,R,C)=(0,0,0) on all sorted subsets, proving R≥29>28. Checked UNSAT proofs for all 55 branches would exclude only the two-red-ends family; keep timeouts unresolved."
  }
}
