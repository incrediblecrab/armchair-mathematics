[
  {
    "idea": "Test whether a large common shift causes an interior coefficient to turn negative at rank four. Take I=(0,1,2,3) and J=(s,s+1,s+2,s+3) for s=24,48,96,192.",
    "why": "At b=0 the entries are factorials. The determinant divided by its diagonal product is exactly ∏_{j=0}^3 j!(s+j)!/(s+2j)!, asymptotic to 12/s⁶. Thus even at fixed rank the permutation terms nearly cancel as s grows. The question is whether cancellation reverses the sign at a particular power of b.",
    "compute": "Write f_n(t)=∏_{h=1}^n(h+(n+1-h)t). For each shift, build only f_s through f_{s+6} in Z[t] and sum the 24 signed polynomial products for D_s=det[f_{s+i+j}]. Its degree is 4s+12, so symmetry reduces the exact scan to 0≤k≤2s+6.",
    "progress_signal": "Return (s,k,[t^k]D_s) for any negative coefficient. If none occurs, all four shifts are excluded at every power, not just near the axes."
  },
  {
    "idea": "Test two separated holes in an otherwise consecutive column list: I=(0,…,r−1), J={0,…,r+1} minus {p,q}, with r=6,8,10,12 and 1≤p<p+2≤q≤r−2.",
    "why": "A two-hole minor depends on a difference of products of one-hole minors. Positivity of both products does not determine the sign of their difference. Varying the hole positions tests this cancellation without changing the rank or the largest moment index.",
    "compute": "At each integer t from 0 through r²+r+1, put C_j=(f_{i+j}(t))_{i∈I}, A=[C_0,…,C_{r−1}], and solve AX=[C_r,C_{r+1}] exactly. The sorted-column minor is D_pq(t)=(−1)^(p+q+1) det(A) det(X[{p,q},:]). One solve supplies every hole pair. Interpolate each D_pq, whose degree is r²+r+1−p−q.",
    "progress_signal": "A certificate is (r,p,q,k,[t^k]D_pq) with a negative integer, not a negative coefficient of X. A clean run excludes all 70 hole pairs at every power."
  },
  {
    "idea": "Look for a sign change confined to one residue class of the exponent when all small columns are even and all large columns are odd.",
    "why": "The product gives f_{2j+1}(−1)=0 and f_{2j}(−1)=(−1)^j((2j−1)!!)^2. Thus at t=−1 the minor splits into two parity blocks after reordering rows, whereas at t=1 it is dense. This suggests testing exponent classes separately; the sign of D(−1) itself is not a certificate.",
    "compute": "Take I=(0,…,2m−1) and J={2j:0≤j<m} ∪ {2m+2g+2j+1:0≤j<m}, with m=4,6,8 and g=0,3,8. For u=1,4 compute det[c_{i+j}(u,t)] modulo t³²−1. Use 32nd-root evaluations over primes congruent to 1 modulo 32 and signed CRT with prime product exceeding 2(2m)![u(N+1)]^S, where N=max(I)+max(J) and S=sum(I)+sum(J).",
    "progress_signal": "If d_k=[t^k]det[f_{i+j}(t)], residue ℓ is exactly Σ_{k≡ℓ mod 32} u^(S−k)d_k. A negative sum guarantees a negative d_k: expand that one original minor and report I,J,k,d_k. Nonnegative sums rule out only these residue tests, not individual negative coefficients."
  }
]
