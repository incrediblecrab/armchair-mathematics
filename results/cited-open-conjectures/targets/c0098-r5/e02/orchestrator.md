{
  "action": "deepen",
  "reason": "A repeated direction is forced: for p≥5 there are more than p unordered pairs. This reduces an exhaustive search to two seed types with one scalar parameter each. The affine frame alone gives six directions, so p=7 is the first prime that needs searching.",
  "hypothesis": {
    "idea": "Test whether a nonplanar completion of a collinear triple or a pair of parallel chords can have at most p directions, starting at p=7,11,13.",
    "why": "Two pairs with the same direction either give three collinear points or lie on distinct parallel lines. In the first case, extend the triple to an affine frame using two points of the set. In the second, choose a point outside the plane of the two lines. Thus an affine change of coordinates puts five points at 0,e₁,e₂,e₃ and either t e₁ (t≠0,1) or e₂+t e₁ (t≠0). These seeds cover every possible counterexample.",
    "compute": "For each seed, add remaining points in a fixed order, normalizing each new difference by its first nonzero coordinate. Prune when the direction count exceeds p or when fewer individually admissible points remain than are needed. For a surviving p-point set, independently enumerate all unordered pairs and return the coordinates, the complete normalized direction list, and the frame determinant 1. If none survives, report only the primes searched exhaustively."
  }
}
