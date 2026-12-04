{
  "action": "extremes",
  "reason": "Start at c=5. The case (r,k)=(2,1) is a cheap exact search; (3,2) is the smallest admissible case with 1<k<r. In the latter, there are only 3^5=243 balanced vertex sets to check.",
  "hypothesis": {
    "idea": "Search for a regular 5-partite tournament with three vertices per class such that deleting one vertex from each class never leaves a directed Hamiltonian cycle.",
    "why": "For these parameters, every 2-balanced cycle uses exactly the vertices left by one such deletion. This makes the deletion test equivalent to the conjecture’s requirement, not merely a necessary condition.",
    "compute": "Use one Boolean per cross-class edge and constrain every outdegree to 2r; indegree is then also 2r. For each candidate orientation, use exact subset path DP on each balanced vertex set to find a directed Hamiltonian cycle. For every cycle found, add a clause requiring at least one of its arcs to reverse, then solve again. First run (r,k)=(2,1), then (3,2). If a candidate survives, output its orientation and independently recompute all degrees and the exact number of balanced sets admitting a cycle, which must be zero. Treat UNSAT as ruling out only the tested parameters and a timeout as inconclusive."
  }
}
