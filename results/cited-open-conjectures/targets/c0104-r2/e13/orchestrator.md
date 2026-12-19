{
  "action": "deepen",
  "reason": "The evidence favors positivity. Rank five at m=21 is the first untested all-gap layer, and it has a new forced zero: J=(1,2,3,4,5) gives x-degree 4, but every determinant term is divisible by x⁵. One finite computation can test whether this is the only exception to the previous support rule.",
  "hypothesis": {
    "idea": "For I=(0,1,2,3,4) and u=0,…,10, the coefficient [x^(D−21)a^u b^(21−u)]H is positive exactly when D−21≥5 or when D−21=4 and j₀=0; otherwise it vanishes.",
    "why": "The stated zeros follow from the factors of x in (8.1). Symmetry covers the other exponent splits, and the Littlewood–Richardson reduction ensures that testing consecutive rows cannot miss a rank-five counterexample in this layer.",
    "compute": "Set j_q=q+Σ_{h≤q}g_h. Interpolate F_u=[a^u b^(21−u)]H(1;a,b)/V(J) on the 80,730 integer points |g|≤22; its degree is at most 22. Check all mixed Newton differences for nonnegativity and F_u for strict positivity at the componentwise minimal gaps satisfying the proposed support rule. If a Newton difference is negative, search for a negative value of F_u itself at integer gaps. Report a counterexample only after independently recomputing its original monomial coefficient from (8.1)."
  }
}
