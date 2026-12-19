{
  "action": "deepen",
  "reason": "The unrestricted two-auxiliary family has an exact search reduction: at fixed neighborhood sizes, the spectrum depends only on the sum of the two clique overlaps. We can minimize R over the overlap split without losing any counterexample.",
  "hypothesis": {
    "idea": "Test asymmetric attachments exhaustively for small k, then target two large-k regimes: both auxiliaries sparse, or one nearly full private auxiliary per clique with unequal deletions and cross-attachments.",
    "why": "Let P=(p_ij) be the 2×2 matrix of attachment fractions and s_j=p_1j+p_2j. Eliminating the nonconstant clique modes gives λ₂+1=k+λ_min(PPᵀ)+O(1/k), while edge counting gives R≥k+Σ_j(√s_j−s_j/2)−o(1). Testing PPᵀ on (1,−1)/√2 bounds the limiting gap below by Σ_j[√s_j−s_j/2−(p_1j−p_2j)²/2]. Each summand is nonnegative and vanishes only for a zero or full private column. Using λ_min itself then leaves only the two stated regimes with zero limiting margin.",
    "compute": "Exhaust k=2 through 24 for both auxiliary-edge choices. Fix the four neighborhood counts and total overlap O. In each clique the sum and sum of squares of the vertex weights 1/√d are affine in its overlap o, so its internal edge contribution is a convex quadratic in o; its auxiliary-edge contribution is affine. Thus for overlaps (o,O−o), test only the feasible integers bracketing the constrained quadratic minimum. Extend the search at large k around the two zero-margin regimes. Certify any hit by giving all counts and a rational t>k−1 with R≤t+1 by radical bounds and S(t) negative definite by exact rational arithmetic."
  }
}
