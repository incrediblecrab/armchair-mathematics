{
  "action": "deepen",
  "reason": "The evidence favors Wilson’s conjecture, but size 15 offers a specific untested case: at μ=(6,4,3,2) and k=−1, seven factors in (1.1) vanish. This forces the diagonal Schur coefficient to vanish but leaves the signs of the strict lower coefficients open.",
  "hypothesis": {
    "idea": "Test every strict Schur target below (6,4,3,2) at k=−1 first, then extend the all-k search to all 155 size-15 sources outside the proved classes.",
    "why": "The seven resonant cells are (1,2), (1,3), (1,4), (1,5), (2,1), (3,1), and (4,1). Each has arm=leg+1. Computing the integral form before specialization retains contributions that would be lost by setting its cell product to zero.",
    "compute": "Reconstruct the generic Schur coefficients by vertical Pieri and (1.1). Scan the exact quotient coefficients for 1≤m=−k≤D, then apply the established finite-difference certificate for m>D. A negative difference is not a witness. For any negative quotient coefficient, report (μ,k,λ,d), the shift, and the signed integer, and verify it independently by (2.5) and Vandermonde extraction."
  }
}
