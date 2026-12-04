REPORT:
No counterexample at \(m=4\) or \(m=5\). The floor jump **reduced** the curvature at both paired sizes, but all four exact gaps \(D=P_{n,k}^2-P_{n,k-1}P_{n,k+1}\) were strictly positive.

Let \(R=P_{n,k}^2/(P_{n,k-1}P_{n,k+1})\), so \(C=\log R\). The integer column certifies each sign: every entry exceeds \(10^{20}\).

| \(m\) | \(n\) | \(k\) | \(\lfloor 10^{20}R\rfloor\), exact | \(m^2C\), approximate |
|---:|---:|---:|---:|---:|
| 4 | 4095 | 139 | 103283406337661606066 | 0.516904665395 |
| 4 | 4096 | 140 | 103181653470089201081 | 0.501133996842 |
| 5 | 15624 | 264 | 102074746284053780817 | 0.513379140771 |
| 5 | 15625 | 265 | 102024652118033820063 | 0.501107138155 |

**Exact reconstruction.** For each width \(w=k-2,\ldots,k+1\), write \(F_w=\sum_d f_dz^d\) and \(-zQ'_w/Q_w=\sum_d s_dz^d\). Start with \(f_0=1\), \(s_0=\cdots=s_w=0\), and \(s_{w+1}=(w+1)/((w+1)!)^2\). The coefficient recurrences used were
\[
s_d=\frac{\sum_{i=1}^{d-1}(6i(d-i)-2d)s_i s_{d-i}-(4d-6)s_{d-1}}
{d((d-1)^2-w^2)}\quad(d>w+1),\qquad
f_d=\frac{f_{d-1}-\sum_{i=1}^d s_i f_{d-i}}d\quad(d\ge1).
\]
By (2.5), the cumulative count is \(A_w=(n!)^2f_n\). I reconstructed each \(A_w\) by CRT with prime product exceeding \((m^6)!\), which uniquely determines it since \(0\le A_w\le n!\). I then **subtracted adjacent cumulative counts before forming either product** and used integer division for the table.

The jump lowered \(m^2C\) by \(0.015770669\) at \(m=4\) and \(0.012272003\) at \(m=5\). Both sides moved closer to the numerical reference \(\kappa(3)\approx0.500760344\). The lattice effect is measurable but looks unpromising as a source of counterexamples; these two pairs do not settle the family for \(m\ge6\) or the conjecture.
