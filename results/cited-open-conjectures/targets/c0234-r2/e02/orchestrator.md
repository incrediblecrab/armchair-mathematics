{
  "action": "deepen",
  "reason": "An exact midpoint search at q=4 tests every circuit through a fixed edge, not just those arising from the weight construction. At half-length n=13 it needs only 3^12 paths per prescribed first edge.",
  "hypothesis": {
    "idea": "Test whether the last coordinate obstructs every shortest circuit at (k,q)=(18,4) or (22,4), corresponding to n=11 or 13.",
    "why": "One search tests both k=2n−4 and k=2n−5: deleting the last coordinate preserves adjacency and nonbacktracking. A midpoint match in the projection need not lift to a match in the full graph.",
    "compute": "For n=11, then 13, enumerate by (1) all nonbacktracking n-step paths from the zero left vertex. Compare paths starting through the zero right vertex against paths starting through each other right neighbor. Join on equal endpoints and require different penultimate colors; these conditions are exactly what makes the two paths a 2n-BC. Count joins using both full and truncated endpoint coordinates. For a positive count, output one pair of color sequences. For a zero count, supply reproducible exhaustive code and justify that every edge can be mapped to the zero edge, or repeat over all edge-orbit representatives, before claiming a counterexample."
  }
}
