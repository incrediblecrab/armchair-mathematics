{
  "action": "deepen",
  "reason": "A repeated direction is unavoidable if a counterexample has at most p directions, since it has p(p−1)/2 pairs. This reduces the search to two explicit five-point seeds and rules out p=7: each seed has four coplanar points determining at least four planar directions, and the fifth point gives four distinct directions outside that plane.",
  "hypothesis": {
    "idea": "Search exhaustively for the smallest counterexample, starting at p=11 and then p=13, by normalizing a repeated direction to e₁.",
    "why": "If three points are collinear, nonplanarity lets us normalize five points to {0,e₁,t e₁,e₂,e₃}, with t≠0,1. Otherwise two distinct parallel secants give the seed {0,e₁,e₂,e₂+t e₁,e₃}, with t≠0. These cases cover every candidate. In the second seed the planar directions are e₁ and the spans of (s,1,0) for s∈{0,−1,t,t−1}; at least three such s are distinct in odd characteristic.",
    "compute": "For each seed and admissible t, extend in a fixed order of the remaining points. Normalize each new difference by its first nonzero coordinate and maintain the union of directions. Permanently discard an extension point once adding it would exceed p directions; prune when too few eligible points remain to reach size p. For any survivor, independently recompute all unordered differences and return the coordinates, affine-frame determinant, and normalized direction representatives with multiplicities. Report a prime as excluded only after exhausting both seed families."
  }
}
