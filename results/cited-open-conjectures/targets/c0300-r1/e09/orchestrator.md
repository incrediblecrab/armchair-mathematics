{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. The endpoint search has a useful next cutoff: ruling out components of orders 13 and 14 would force any counterexample to have at least 16 degree-three vertices, regardless of subdivision lengths.",
  "hypothesis": {
    "idea": "Every planar, degree-compatible collection of length-two and length-three paths added to an eligible component H of order 13 or 14 admits a distribution with all vertex marginals 3/8.",
    "why": "With endpoint marginals 3/8, a length-two path requires endpoint intersection at least 1/8, and a length-three path requires at most 1/4. These conditions suffice because path interiors can be sampled conditionally on the endpoints. Failure with all constraints imposed is not itself a counterexample: the conflicting paths may not fit in one planar subcubic graph.",
    "compute": "Enumerate eligible connected H at orders 13 and 14 and test all endpoint constraints together by rational LP. On failure, isolate a minimal infeasible subset and build its paths. If that graph is ineligible, branch by omitting each constraint of the subset in turn: every legal collection must omit at least one. For a legal failure, output the edge list and nonnegative integer vertex weights, compute their total W and exact maximum independent-set weight A, and verify 8A < 3W."
  }
}
