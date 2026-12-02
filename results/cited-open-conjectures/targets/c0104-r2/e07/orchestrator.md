{
  "action": "deepen",
  "reason": "A one-parameter gap family trades breadth of shapes for depth of coefficient layers. Unlike the earlier multivariate gap tests, the sign on an entire integer ray is decidable even when some Newton differences are negative.",
  "hypothesis": {
    "idea": "Test paired columns separated by growing gaps: take ranks r=5,6, rows i_j=j, and columns j_k=k+g(s+floor(k/2)) for 0≤k<r, g≥0, s∈{0,1}. Test every split u+v=m through m=3d, where d=binom(r,2).",
    "why": "The pairs retain adjacent columns while their separation grows. For g>0, s=0 retains the P₀ corner and s=1 removes it. At g=0 the determinant has total degree 2d, so the scan starts with every coefficient of the consecutive minor and reaches previously untested interior layers as the gaps open.",
    "compute": "At x=1, divide [a^u b^v]H by the positive column Vandermonde. The logged degree bound makes this a polynomial in g of degree at most 2(m−d) for m≥d; lower layers vanish. Thus g=0,…,4d suffices to interpolate every target exactly. For each nonzero polynomial, isolate its real roots and test an integer in every negative interval meeting the nonnegative integers. If one fails, recompute the original unnormalized determinant coefficient and report I, J, x^(ΣI+ΣJ−m)a^u b^v, and its signed integer coefficient."
  }
}
