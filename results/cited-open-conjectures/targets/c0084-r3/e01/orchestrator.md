{
  "action": "swarm",
  "reason": "For fixed endpoints, only one parabolic needs testing: the largest admissible J gives the fewest eligible neighbors without changing any defect. This makes an exact search across several Weyl types practical.",
  "hypothesis": {
    "idea": "Look for x with zero defect where positive defect occurs above x, but every positive-defect reflection neighbor of x lacks a right descent shared by x and w.",
    "why": "Take J = D_R(x) ∩ D_R(w), where D_R denotes right descents. This J is spherical because it is contained in the descent set of x. Every parabolic for which both endpoints are maximal has index set contained in J, so any counterexample for those endpoints persists for this J.",
    "compute": "Search finite B3, B4, D4 and F4 alongside length-bounded affine A2, C2 and G2. For each w, form the exact interval I_w and compute degrees using all reflection edges, not just covers. For each zero-defect x below a positive-defect vertex, test every reflection neighbor z with x < z ≤ w and J ⊆ D_R(z). Return a hit with reduced words for x, w and a positive-defect witness, plus exact degrees at the witness, x and every eligible neighbor."
  }
}
