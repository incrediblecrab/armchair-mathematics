{
  "action": "deepen",
  "reason": "Attack the full quadratic case through convex geometry. Adding a multiple of ∑ᵢ(xᵢ²−1) leaves every cube value unchanged and can make the quadratic part positive definite. Completing the square then represents the negative set as the preimage of a ball. This includes overlapping and unequal blocks without assuming independence.",
  "direction": "bound",
  "hypothesis": {
    "idea": "First prove I ≤ O(√(rn)) when the ball representation has rank r. Write the exterior cube vertices as a finite union of separating halfspaces. Add them one at a time, retaining the cancellation from edges into the previous union.",
    "why": "For a halfspace with coordinate orientation s that adds a new set B, the increase in influence is at most 2 E[1_B(X)⟨s,X⟩]: every new boundary edge points downward, while edges into the old union disappear. The sets B are disjoint, and the possible orientations are signs of linear functionals on n vectors in ℝʳ. Their expected maximum against random signs is O(√(rn)) by VC entropy, without a log n loss.",
    "compute": "Derive the exact telescoping identity, including its nonnegative slack: each downward edge from B into the old union contributes twice to the slack in undirected edge counts. Then test whether ordering the tangent halfspaces can make that slack cancel the excess orientation score for high-rank balls. The rank bound alone does not settle even d=2."
  }
}
