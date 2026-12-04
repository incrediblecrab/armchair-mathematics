{
  "action": "deepen",
  "direction": "notP",
  "reason": "Search over tetrahedron shape as well as cylinder bases. An invertible affine map preserves coverage, so one exact cover can be tested on every affine image without rebuilding its incidence data.",
  "hypothesis": {
    "idea": "A cover mixing opposite-edge axes with ridge-bad mixed slopes may beat the threshold on a nonregular tetrahedron even if it is too expensive on the regular one.",
    "why": "For a tetrahedron T of volume V, the minimum shadow is 3V divided by its longest edge length. Under an invertible linear map L, a cylinder of unit axis u and base area b has new orthogonal base area |det L| b/‖Lu‖. Thus, writing Q=LᵀL and normalizing the longest transformed edge to 1, the exact violation test is Σᵢ bᵢ/√(uᵢᵀQuᵢ) < 3V/2.",
    "compute": "For each actual polyhedral cover of a fixed reference tetrahedron, minimize that convex objective over Q ≻ 0 subject to eᵀQe ≤ 1 for all six edge vectors e; scaling forces a longest-edge constraint to bind. Alternate this metric step with an integral set-cover search at fixed Q, using quotient polygons and their exact pullback arrangement rather than sampled points. For a strict candidate, extract a rational invertible L, certify coverage cell by cell including boundaries, and verify the strict area inequality exactly."
  }
}
