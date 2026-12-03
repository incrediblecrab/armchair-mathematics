{
  "action": "deepen",
  "reason": "The rank-11 staircase had its strongest observed central cancellation at an intermediate degree. Rank 12 is the next test, but the ratio Q/P alone does not predict a sign change: the decisive quantity is the exact integer P−Q.",
  "hypothesis": {
    "idea": "For λ=(22,20,…,2,0) in exactly 12 variables, a negative coefficient may occur at the central content (11,…,11) or a small redistribution of it.",
    "why": "The staircase center exhibited substantially more cancellation at rank 11 than at rank 10. Nearby contents change the Kostka weights of the same signed Schur terms, so they can be tested without rebuilding the Schur table.",
    "compute": "Compute all 67 degree coefficients at the center using arbitrary-precision integers. Then test every dominant α of total 132 with 1 ≤ Σᵢ max(αᵢ−11,0) ≤ 4, reusing each content’s Kostka vector across degrees. For any negative result, independently certify its exact value by extracting [x^(α+ρ)t^k] from A(x^λ∏_{i<j}(x_i+t x_j))∏_{i<j}(1−x_j/x_i)^(-1), expanding in nonnegative powers of x_j/x_i. This is the defining alternant with the Vandermonde inverted and does not use the signed Schur table."
  }
}
