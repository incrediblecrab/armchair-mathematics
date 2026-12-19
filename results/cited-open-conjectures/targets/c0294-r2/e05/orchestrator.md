{
  "action": "deepen",
  "reason": "One ten-vertex test could settle c=5, k=2 for every r. The uniform bound E[W′]≤15/4 implies that at least 1/16 of balanced subsets have W′≤3, and W′≤2 is already settled.",
  "hypothesis": {
    "idea": "Every orientation of K_{2,2,2,2,2} with W′=3 has a directed Hamilton cycle.",
    "why": "A source or sink contributes 4 to W′, so exactly two patterns remain: one vertex with minimum semidegree 1 and one with 2, or three vertices with minimum semidegree 2. All other vertices have outdegree in [3,5].",
    "compute": "Encode the 40 edge orientations as Boolean variables. Enumerate exceptional-vertex placements and low-indegree versus low-outdegree choices up to class permutations, within-class swaps, and global reversal. Forbid each cyclic order with adjacent vertices in distinct classes, fixing vertex 0 first but retaining both directions. Independently check an UNSAT proof for every case. If SAT, retain the orientation and verify its degrees and zero Hamilton-cycle count by subset DP; it would refute the local hypothesis, not the conjecture."
  }
}
