{
  "action": "deepen",
  "reason": "The affine D₄ near miss admits a targeted change: replace its top w by s₃w. Since x and its sole detector s₃x have different degrees, s₃ cannot be a left descent of w. The new top is one step higher, retains J, and makes the two degrees equal. This tests whether the separate positive witness z survives when the sole detector is neutralized.",
  "hypothesis": {
    "idea": "A counterexample may arise by enlarging a near-miss interval just enough to make it invariant under its sole detecting reflection, while keeping the start at zero defect.",
    "why": "For the logged D₄ triple, [e,s₃w]=[e,w]∪s₃[e,w]. Thus x stays at zero exactly when it gains one reflection neighbor, and z stays positive exactly when it gains at least one. If both tests pass, s₃x is automatically neutral; only the other upward maximal neighbors need testing.",
    "compute": "Test w′=s₃w on the explicit triple first. Then apply the same test to sole-detector D₄ pairs through minimal top length 22. For a nonsimple sole detector tx, if the simple support L of t is spherical, take w′ maximal in W_L w. Its interval is W_L[e,w], so x and tx again have equal degree. With m=ℓ(w′)−ℓ(w), retain starts gaining exactly m neighbors and witnesses z gaining more than m−q_w(z). For each survivor, enumerate every upward reflection neighbor in M_J below w′, including newly admitted noncovers, and compute its full degree."
  }
}
