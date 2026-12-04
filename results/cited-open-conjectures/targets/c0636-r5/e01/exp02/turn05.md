REPORT:
**No counterexample found.** At \(n=61\), the first size beyond the paper’s finite check, tuning the box corrections made the odd statistic agree with the even statistic to more than 53 decimal places. The difference was still positive. In fact, the exact computation verified the conjecture at **every degree for \(n=61\)**.

Write \(E,O\) for the even and odd statistics and \(C=E-O=[q^t]P_n(q)\). The strongest cancellation tested in the first half occurred at \(\lambda=136,\ h=830,\ m=305,\ t=231635\). Its exact relative margin satisfies
\[
193633\ \le\ 10^{59}\frac{C}{E}\ <\ 193634,\qquad E>0.
\]
The computation through \(D/2=231802\) found only one negative coefficient, \([q]P_{61}=-1\), and zeros only at degrees \(3,5,7\). Reciprocity supplies the other half: the only other negative is \([q^{463603}]P_{61}=-1\).

For **fixed \(\lambda=8\)**, the exact scaled margins decreased along the following sequence:

| \(h\) | \(n\) | \(t\) | \(\lfloor 10^{12}C/E\rfloor\) |
|---:|---:|---:|---:|
| 80 | 8 | 2873 | 2281625623 |
| 160 | 20 | 13735 | 1286016783 |
| 320 | 48 | 63644 | 476763347 |
| 390 | 61 | 97743 | 297194051 |
| 512 | 86 | 178224 | 257940618 |
| 640 | 113 | 289526 | 191820552 |

To reproduce the sign test, initialize the truncated coefficient array with \((1,-2,1,0,\ldots)\). For each \(j\in\{1,\ldots,m,2m-1,3m-1\}\), update \(x_i\gets x_i+x_{i-j}\) in **ascending** degree. Copy the array, then for each \(d=5m+1,\ldots,6m\) update in **descending** degree, adding \(x_{i-d}\) in one copy and subtracting it in the other. At degree \(t\) the copies give \(E+O\) and \(C\), respectively.

The tuning works as a way to produce near-cancellation, but the exact signs favor the conjecture, not a counterexample. Even at \(h=640\) the active mass was in \([4.522626,4.522627)\), well below its predicted limit of \(8\); the fixed-\(\lambda\) data do not establish the limiting margin or a uniform sign bound.
