{
  "action": "extremes",
  "reason": "At the high-x edge, one finite computation can test an infinite family of nonprincipal minors. Start with order 4 and a⁵b⁵: this reaches the untested mixed region, and the normalized coefficient has degree at most eight in the column gaps.",
  "hypothesis": {
    "idea": "For initial rows and arbitrary columns, the first few high-x coefficients, divided by the column Vandermonde, have nonnegative coefficients in the binomial basis of the column gaps.",
    "why": "Set x=1, a=st, b=t. By Newton's identities and power sums, [t^h]P_n(1;st,t) is polynomial in n of degree at most 2h. Thus [s^k t^m] of the determinant has total index degree at most 2m. It alternates separately in the row and column indices, so division by both Vandermondes leaves degree at most 2m−r(r−1). Both Vandermondes are positive on admissible indices.",
    "compute": "Take I=(0,…,r−1), g₁=j₁ and gᵤ=jᵤ−jᵤ₋₁−1. Start with (r,m,k)=(4,10,5), then test r=5, m=10,…,14 and 5≤k≤m/2. Evaluate the normalized coefficient exactly on |g|≤2m−r(r−1) and take mixed forward differences at zero. Nonnegative differences certify every J for that triple. A negative difference alone is not a counterexample: use the recovered polynomial to find an integer gap vector with negative value, then verify [x^(ΣI+ΣJ−m)a^k b^(m−k)] directly from (8.1)."
  }
}
