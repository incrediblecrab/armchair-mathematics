{
  "action": "deepen",
  "reason": "Size 13 is the first degree not settled for every negative k. Reconstructing the generic Schur coefficients once lets the same calculation test every m=−k, rather than sampling more shapes or degree bands.",
  "hypothesis": {
    "idea": "A first failure may occur strictly below a resonant partition. Test every Schur coefficient for (μ,m)=((5,4,3,1),1) and ((7,4,2),2) first, then complete size 13.",
    "why": "In both priority cases the bottom-left cell has arm=m(leg+1), so the diagonal coefficient vanishes. That identifies where to look, but gives no sign information about the surviving coefficients.",
    "compute": "Recover the exact arrays [q^a t^b s_λ]J_μ at generic parameters before specializing. For each unresolved μ of size 13, scan every quotient degree for 1≤m≤D, then apply the established finite-difference certificate for m>D. A negative difference alone is not a witness. For any actual negative coefficient, report μ,m,λ,d and its integer value, independently recomputed from (2.5) by Vandermonde extraction and exact division."
  }
}
