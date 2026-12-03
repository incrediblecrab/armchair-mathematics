REPORT:

**All 12 central coefficients are strictly positive.** The odd-shifted consecutive minors tested give no counterexample. Even in the case with the strongest cancellation, \((r,d)=(6,1)\), the negative terms contribute less than \(0.0734\%\) of the positive mass, and the exact coefficient is
\[
[a^{18}b^{18}]\det[c_{1+i+j}]_{0\le i,j<6}
=8608484818186486541968656.
\]

For each minor, I computed the integer coefficients \(g_j\) of the paired-factor determinant and formed \(T_j=g_j\binom{D-2j}{D/2-j}\). Let \(P\) be the sum of the positive \(T_j\) and \(N\) the sum of the absolute values of the negative ones. The table gives the exact integers \(\lfloor 10^6 N/P\rfloor\); the requested coefficient is \(P-N\).

| Order \(r\) | \(d=1\) | \(d=3\) | \(d=5\) | \(d=9\) |
|---:|---:|---:|---:|---:|
| 6  | 733 | 6 | 0 | 0 |
| 10 | 80 | 0 | 0 | 0 |
| 14 | 8 | 0 | 0 | 0 |

Every case had negative \(g_j\); a zero in the table means their weighted contribution was **below one part per million**, not absent. I independently recovered each central coefficient by evaluating the determinant directly from (8.4) at \((a,b)=(1,t)\) for \(t=0,\ldots,D\) and interpolating exactly.

At shift \(1\), cancellation weakened as the order increased; at shifts \(5\) and \(9\), it was below one part per million at every tested order. **The central-coefficient hypothesis is unpromising on this grid.** These results support, but do not establish, the joint coefficientwise conjecture.
