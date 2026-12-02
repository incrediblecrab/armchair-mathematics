[
  {
    "idea": "Test rank three with row and column gaps both proportional to the square root of the common shift: I=(0,q,3q), J=(s,s+2q,s+3q), s=mq².",
    "why": "The evidence so far favors positivity, but fixed-gap shift tests miss this regime. At b=0 the entries are factorials, and s!(s+qu+qv)!/((s+qu)!(s+qv)!) tends to exp(uv/m). Thus competing permutation terms neither become identical in relative size nor separate by a factor growing with q.",
    "compute": "Take q=4,8,12 and m=1,4. Build C_n(1,t)=∏_{h=1}^n(h+(n+1−h)t) by integer polynomial multiplication. Expand the six signed determinant terms and inspect every coefficient through degree D/2, where D=3s+9q; symmetry covers the rest.",
    "progress_signal": "A negative c_k gives the certificate (I,J,k,c_k), with c_k=[a^(D−k)b^k]det[C_{i+j}]. Otherwise all six crossover minors are excluded in full, up to D=1836."
  },
  {
    "idea": "Test whether three simultaneous column replacements produce a negative coefficient that one- and two-column replacements miss.",
    "why": "Replacing three columns introduces a signed 3-by-3 determinant of replacement coordinates. Positivity of the smaller replacements does not settle that cubic expression. Using three unequally spaced new columns also distinguishes this test from deleting columns of a short arithmetic progression.",
    "compute": "For r=9,12 take I=(0,…,r−1), remove any triple H from {1,…,r−2}, and append E=(r+1,r+4,r+9) to the surviving columns of I to form J. At each integer t=0,…,176 form B=[C_{i+j}(1,t)] for columns I and U for columns E. Solve BX=U once. Each desired value is det(B) det(X[H,:]) times (−1)^(Σ_{h∈H}(r−1−h)−3). Interpolate over the rationals; the maximum degree is 176.",
    "progress_signal": "This recovers every ordinary coefficient of 35+120=155 minors. Confirm any negative coefficient by interpolating the original sorted-column determinant directly, independently of the replacement sign."
  },
  {
    "idea": "Look for an off-center band of negative coefficients in high-rank minors whose column gaps widen gradually rather than forming separate blocks.",
    "why": "If the ordinary coefficients c_k are nonnegative, every tilted sum Σ_k c_k v^(D−k)p(2k−D)² is nonnegative. Unlike the sign of F(1,−1), a negative value here guarantees that an ordinary coefficient is negative. Changing v probes different parts of the coefficient list.",
    "compute": "For r=16,20,24 and 0≤u<r set i_u=u, j_u=u+floor(u²/(r−1)), D=ΣI+ΣJ. For v=1,2,4 compute m_d=d![z^d]det[C_{i+j}(v exp(−z),exp(z))] through d=8 by truncated fraction-free elimination. Test the 5-by-5 matrix [m_{p+q}] for positive semidefiniteness by exact principal minors: m_d=Σ_k c_k v^(D−k)(2k−D)^d.",
    "progress_signal": "On a failed test, interpolate det[C_{i+j}(1,t)] for that I,J and report k and its exact negative integer coefficient, not just the failed inequality. If all screens pass, expand the r=16 minor in full; passing screens alone do not exclude individual negatives at ranks 20 and 24."
  }
]
