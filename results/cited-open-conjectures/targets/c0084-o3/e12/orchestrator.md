{
  "action": "synth",
  "reason": "The evidence favors the assertion: all 14,252 mixed-lift bases missed by covers still had a detector. Rather than increase the length cutoff, test whether detection transfers across a zero-to-zero cover within a single root plane.",
  "hypothesis": {
    "idea": "Let A(v) be the reflection labels s with v < sv ≤ w and q_w(sv) > 0. If x ⋖ y = rx, both defects are zero, and A(y) is nonempty, then there exist t in A(y) and s in A(x) such that the root of s lies in the span of the roots of r and t.",
    "why": "This local statement would imply the assertion. On a saturated chain to the first positive vertex, its predecessor has a detector; transfer across successive zero-to-zero covers would give one at the base. The root-plane condition makes a rank-two proof strategy testable without assuming any bound on reflection rise.",
    "compute": "Test the mixed lifts and affine B₃ and G₂ intervals using all upward reflection labels. For each eligible cover, test root dependence by exact matrix rank in simple-root coordinates, retaining the affine coordinate. For the smallest failed transfer, distinguish A(x) empty (a candidate counterexample requiring an independent degree certificate) from A(x) nonempty (only the root-plane hypothesis fails)."
  }
}
