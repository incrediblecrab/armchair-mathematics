{
  "action": "deepen",
  "reason": "The single-hole tests reached rank 16, but deleting two columns introduces a difference of products that those tests never see. Searching all hole pairs tests that cancellation directly without guessing which gaps or coefficients are most vulnerable.",
  "hypothesis": {
    "idea": "A negative ordinary coefficient may first appear when two interior columns are omitted, especially on a shifted or widely spaced column grid.",
    "why": "By Jacobi’s complementary-minor identity, a two-hole minor is a signed full determinant times a 2-by-2 inverse minor. One exact factorization per evaluation point therefore serves every hole pair.",
    "compute": "Take I=(0,…,r−1) and form J by deleting every pair of interior entries from (s,s+d,…,s+(r+1)d). Start with (r,s,d)=(8,0,1),(12,0,1),(16,0,1),(8,0,2),(12,12,1). Using C_n(1,t)=∏_{h=1}^n(h+(n+1−h)t), interpolate each minor exactly from D+1 nonsingular integer evaluation points, where D=ΣI+ΣJ. Inspect every ordinary coefficient through degree ⌊D/2⌋; symmetry covers the rest. Verify any negative c_k by direct polynomial determinant modulo t^(k+1), and report I,J,k,c_k."
  }
}
