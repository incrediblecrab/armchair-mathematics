{
  "action": "deepen",
  "reason": "The last two epochs pursued notP. For P, the regular tetrahedron gives a sharp test: the known density has exactly the required mass and satisfies all six edge bounds. Try to repair its excessive chord integrals without losing those bounds.",
  "direction": "P",
  "hypothesis": {
    "idea": "Correct the scaled density 1+1_O by signed functions with zero X-rays in all six edge directions. Seek a nonnegative corrected density whose integral along almost every line in each direction is at most 1.",
    "why": "For edge-parallel shifts v₁,…,v₆, the correction ∏ⱼ(τ_vⱼ−I)φ integrates to zero along each edge direction by translation invariance. If all translated supports stay in the tetrahedron, this preserves both the sharp edge marginals and the mass A/2. The remaining constraint is the actual Euclidean chord bound, not the stronger direction-normalized bound.",
    "compute": "Use tetrahedral symmetry and rational polyhedral indicator functions φ. Optimize their coefficients for nonnegativity and chord bounds, adding violating lines as constraints. For a rational candidate, certify the bound over continuous directions and offsets by splitting lines according to the ordered cell faces they cross; sampled directions alone are not a certificate. A successful density proves the bound for arbitrary Borel cylinder covers of the regular tetrahedron, not yet for general K."
  }
}
