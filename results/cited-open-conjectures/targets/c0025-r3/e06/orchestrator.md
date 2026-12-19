{
  "action": "team",
  "reason": "Target untested doubly transitive actions. If K fixes an ordered pair of distinct points and f(g) is the number of fixed points, then δ = (1/|K|)Σ_{g∈K} 1/f(g). This follows by counting fixed ordered pairs with weight 1/f(g). It gives an exact certificate using a much smaller subgroup, without a character-table library.",
  "hypothesis": {
    "idea": "Test three branches: the 176-point HS and 276-point Co₃ actions; Sp(2m,2) on plus-type quadratic forms; and the natural doubly transitive actions of PSU₃(q), Suzuki, and small Ree groups.",
    "why": "The logged HS and Co₃ stabilizers are not the point stabilizers of these actions, and the symplectic calculation addressed minus type. The pair formula identifies what could drive δ below 89/325: pair-stabilizer elements that frequently fix more than the chosen two points.",
    "compute": "For HS and Co₃, extract K from the stated permutation representation and tabulate f on its conjugacy classes; check |K| = 1440 and 6531840 respectively. For Sp(2m,2), take K = O(Q)_v for a plus form Q and a nonzero singular vector v; f(g) is the number of Q-singular vectors in Fix(g), including zero. For the twisted rank-one families, use the cyclic two-point torus and count its fixed points on the remaining points, treating the identity separately. Compare the resulting rational sums exactly."
  }
}
