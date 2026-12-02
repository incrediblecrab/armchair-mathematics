[
  {
    "idea": "Test rank 4 with one small column and three adjacent large columns: I=(0,1,2,3), J=(s,N,N+1,N+2).",
    "why": "The three large columns have strongly cancelling permutation terms: at b=0 their adjacent factorial cross-ratios are (n+2)/(n+1), tending to 1. The fixed column makes this different from shifting the entire minor.",
    "compute": "Take s in {0,3} and N in {16,32,64,128,256}. Form C_n(1,t)=∏_{h=1}^n(h+(n+1-h)t). Expand the 24 signed products over Z[t] and scan through the midpoint of degree D=s+3N+9.",
    "progress_signal": "Record (s,N,k) and the separate even- and odd-permutation coefficient sums at k. If the odd sum exceeds the even sum, their difference in determinant order is the exact negative coefficient. Otherwise symmetry excludes all ten minors, including their interiors."
  },
  {
    "idea": "Test every single-column deletion from a high-rank leading block, not just its contiguous minors.",
    "why": "Deleting an interior column gives a signed coefficient of an orthogonal polynomial. The Stieltjes property fixes that sign at each numerical t≥0, but not coefficient by coefficient in t. All hole positions can be tested together.",
    "compute": "For r in {8,12,16}, take I=(0,…,r−1) and J={0,…,r} minus {h}, with 1≤h<r. At each integer t=0,…,r², compute the maximal cofactors of [C_{i+j}(1,t)] for i<r, j≤r. Equivalently, append the row (1,z,…,z^r): (-1)^(r+h) times its determinant's z^h coefficient is the desired minor. Interpolate exactly in t; its degree is r²−h.",
    "progress_signal": "A negative interpolated coefficient gives (r,h,k) and its integer value. If none is negative, this excludes every interior hole at all three ranks, rather than only selected coefficient orders."
  },
  {
    "idea": "Look for an exponent residue class with negative total weight when the even columns precede the odd columns.",
    "why": "C_{2j+1}(1,−1)=0 whereas C_{2j}(1,−1)=(-1)^j((2j−1)!!)^2. With balanced row and column parities, only parity-matched permutations survive at −1. This suggests testing residue sums of ordinary coefficients, whose negativity, unlike a negative symmetric-basis coefficient, implies a genuine failure.",
    "compute": "For m in {6,8,10}, take I=(0,…,2m−1) and J=(0,2,…,2m−2,2m+1,2m+3,…,4m−1). For (v,u) in {(1,1),(2,1),(4,1)}, compute det[C_{i+j}(v,uz)] modulo z^16−1 by division-free elimination. Writing c_k=[t^k]F(1,t) and D=∑I+∑J, residue ℓ gives exactly ∑_{k≡ℓ mod 16} c_k v^(D−k)u^k.",
    "progress_signal": "If a residue sum is negative, interpolate that minor over Z and extract a negative c_k in the flagged class as the certificate. Nonnegative sums do not exclude individual negative coefficients; the existing evidence still favors positivity."
  }
]
