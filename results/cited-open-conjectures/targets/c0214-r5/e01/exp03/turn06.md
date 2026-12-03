REPORT:

**No counterexample exists with \(\lambda_1\le 13\).** All 20,050,108 pairs \(\mu\subsetneq\lambda\subseteq(13,12,\ldots,1)\) have nonnegative coefficients in every degree. The linear coefficient was strictly positive for every connected shape and zero for every disconnected shape. This includes 8,064,728 connected shapes with at least three minimal and three maximal cells.

| Maximum allowed \(\lambda_1\) | Connected: positive linear term | Disconnected: zero linear term | Many-corner subset of connected |
|---:|---:|---:|---:|
| 9 | 62,230 | 29,636 | 11,145 |
| 10 | 229,284 | 122,408 | 68,420 |
| 11 | 852,972 | 497,058 | 365,790 |
| 12 | 3,200,184 | 1,996,020 | 1,776,736 |
| 13 | 12,093,004 | 7,957,104 | 8,064,728 |

The all-degrees conclusion is exact. For diagram-containment zeta matrix \(Z\), the successive level ideals of a filling give \((Z^t)_{\mu\lambda}=|\mathrm{ShPP}_{\lambda/\mu}(t-1)|\). I computed the linear coefficients by integer strict-chain sums through width 11 and independently by linear-extension descent histograms through width 13. These coefficients are the entries of \(L=\log Z\); since none is negative, every coefficient matrix \(L^k/k!\) is entrywise nonnegative. The smallest many-corner linear coefficient through width 13 was \(2707/44618574\), attained at \(\lambda=(13,12,11,10,9,8,7,6,5,3,1)\), \(\mu=(4,2)\).

**The seed family can also be ruled out for every parameter.** Take \(\lambda=(2m-1,2m-3,\ldots,1)\), let \(\mu\) consist of the positive terms of \(2m-4,2m-6,\ldots\), and write \(F_m(t)\) for its filling polynomial. The seed is \(m=5\), with linear coefficient \(1/630\). Exact computations through \(m=100\) verified the recurrence
\[
4(2m-1)F_m
=2(1+t)(m-1+t)F_{m-1}
 +(1+t)^2\sum_{i=1}^{m-1}F_iF_{m-i},\qquad F_1=t.
\]

Here is why it holds beyond the tested range. Index the middle entries of successive three-cell rows by \(b,c\in\{1,\ldots,t\}\), adding one to each filling entry. The two overlapping columns give the factor \(H_{bc}=\min(b,c)(t+1-\max(b,c))\). The endpoint factors are \(e_b=t+1-b\) and \(g_b=b(t+1-b)\). Thus \(F_m=e^\top H^{m-2}g=\mathbf1^\top H^{m-1}\mathbf1\) for \(m\ge2\), using reflection symmetry and \(H\mathbf1=(t+1)g/2\).

Now \(H=(t+1)K^{-1}\), where \(K\) is tridiagonal with diagonal \(2\) and neighboring entries \(-1\). Setting \(\sin^2 z=(t+1)x/4\), the vector \((I-xH)^{-1}\mathbf1\) has entries \(\cos((2j-t-1)z)/\cos((t+1)z)\), as verified by the tridiagonal recurrence with boundary values \(1\) at \(j=0,t+1\). Summing gives
\[
\sum_{m\ge1}F_m(t)x^{m-1}=\frac{\tan((t+1)z)}{\tan z}-1.
\]
Differentiating and comparing coefficients gives the displayed recurrence. Its right side preserves coefficientwise nonnegativity, and its linear term gives \([t]F_m=2/(m\binom{2m}{m})\).

So the seed’s linear coefficient tends to zero **from above**, not toward a sign change. The compact many-corner search supports the conjecture; any counterexample must have \(\lambda_1\ge14\) and lie outside this seed family.
