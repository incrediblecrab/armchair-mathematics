{
  "action": "deepen",
  "direction": "notP",
  "reason": "Test the transverse-cloud stretch argument with axes perpendicular only to the current chord. This retains the local stretch certificate but removes the fresh-axis hypothesis that forced the doubling constant to grow.",
  "hypothesis": {
    "idea": "Transport an orthogonal frame with each chord. In coordinates where the chord vector is L·Qe₀, place a transverse displacement L·h·Qu for a unit cloud direction u perpendicular to e₀. Update the frame by the plane rotation Rᵤ taking e₀ to (e₀+h·u)/√(1+h²).",
    "why": "The child chord is exactly L√(1+h²)·QRᵤe₀, so the construction preserves local Hilbert distances without allocating new axes at each depth. For a single direction and its negative, the rotations commute and 2ⁿ sign histories give at most n+1 endpoints at depth n. The question is whether comparable packing control survives for a cloud that forces stretch.",
    "compute": "Express the vertices as scaled rotation products. First verify the stretch recurrence for the transported cloud; then bound separated sets in balls of the full vertex set, including mixed depths, up to the depth needed to exceed D. A counterexample family needs one doubling bound independent of both k and D. If noncommuting rotations instead force growing packing before that depth, prove that obstruction for this construction."
  }
}
