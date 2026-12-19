{
  "action": "deepen",
  "reason": "The previous joins kept the tight patches disjoint. Overlapping tight patches must agree on the entire distribution of their shared vertices, not just on each vertex’s 3/8 marginal. That gives an exact compatibility test even when the union has slack in the independence bound.",
  "hypothesis": {
    "idea": "Two tight patches may induce incompatible distributions on a shared nonclique. Use the five logged 16-vertex patches and the 8-vertex cycle C8 with chords 0–4 and 1–5. The latter is tight: the alternating sets are the only 4-sets independent in C8, and each chord destroys one.",
    "why": "For a tight patch A, every feasible distribution uses only maximum independent sets and has every marginal exactly 3/8. If A and B intersect in S with no edges between their private vertices, their union is feasible if and only if their distributions can give identical probabilities to every trace I∩S. Sufficiency follows by coupling the two sets conditional on their common trace.",
    "compute": "Enumerate proper induced nonclique overlaps of the seeds up to symmetry, including disconnected overlaps. Identify the shared vertices and retain only simple, planar, triangle-free unions of maximum degree three. Solve the trace-matching LP exactly on the two lists of maximum sets. For any infeasible union, output its edge list and extract nonnegative integer weights w from the full independent-set LP; certify the hit by computing α_w exactly and checking 8α_w < 3w(V)."
  }
}
