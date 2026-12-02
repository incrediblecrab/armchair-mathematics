{
  "action": "deepen",
  "reason": "The remaining order-23 arm cases come from bridgeless, non-3-edge-colorable simple cubic kernels on 22 vertices. Testing them can finish the arm census; a missing L/R guarantee alone is not a counterexample.",
  "hypothesis": {
    "idea": "Some remaining kernel has an edge whose subdivision produces an arm with neither L nor R, and three arms including it can force |D| ≥ 4 at a hub.",
    "why": "A 23-vertex arm has weight −1 exactly when 11 vertices are black. With a black parent, a white-port witness gives L; a black-port witness and its reversal give R. Only arms failing both tests need full weight spectra.",
    "compute": "Subdivide one edge per automorphism orbit of every remaining kernel, including those with 2-edge-cuts. Test both port colors at exactly 11 black vertices, counting the parent edge for validity. For every double miss, compute all O(d), S(d) states. Test triples with repetition from those arms and the exact L and R caps: a black hub fails exactly when no three weights sum to −3, −1, or 1 using at most one S. For any survivor, save its edge list, check simplicity and cubicity, and independently certify UNSAT by forbidding monochromatic neighbor–vertex–neighbor triples with n/2−1 ≤ |B| ≤ n/2+1."
  }
}
