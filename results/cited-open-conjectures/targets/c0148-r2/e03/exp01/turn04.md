REPORT:
**No counterexample was found.** Across all 300 four- and five-row Schur targets in the specified rectangles, 274 Schur coefficients vanished identically. The other 26 contained 2,620 positive \(q\)-coefficients and no negative ones.

| \(h=-k\) | \(\mu\) | Normalizing shift | Nonzero / tested, 4 rows | Nonzero / tested, 5 rows | Maximal nonzero target \(\lambda_0\) |
|---:|---|---:|---:|---:|---|
| 2 | \((8,8,1,1)\) | \(q^{62}\) | 0 / 24 | 6 / 39 | \((5,5,4,2,2)\) |
| 3 | \((12,12,2,2)\) | \(q^{150}\) | 0 / 67 | 20 / 170 | \((8,8,6,3,3)\) |

In each case, a tested target was nonzero **exactly when it was dominated by \(\lambda_0\)**. Every nonzero polynomial was palindromic, with coefficient 1 at each endpoint and strictly positive coefficients between them. For \(\lambda_0\) at \(h=2\), the support was degrees 28–72 and the coefficient at degree 50 was \(40{,}545{,}736\). At \(h=3\), the support was 77–179 and the coefficient at degree 128 was \(3{,}618{,}057{,}408{,}446{,}786\).

The simple pole was canceled **before** specialization. With \(\theta=(4h,3h+1,3h+1)\), horizontal-strip branching and five-variable Vandermonde extraction gave \(G=[s_{\lambda^c}]J_\theta=\sum g_{ab}q^at^b\). Integer reconstruction was exact: the CRT modulus exceeded twice the bound \(120\cdot10^{|\theta|}\) from (2.5). For every target, \(G(q,q^{-h})=0\). Setting \(t=q^{-h}z\), the coefficient of \(1-z\) was \(-\sum b\,g_{ab}q^{a-hb}\); multiplying it by \(\left.(1-z)c_\mu/c_\theta\right|_{z=1}\) and applying the stated shift and division by \((q-1)^{|\mu|}\) gave the polynomials tested above. Their five-variable principal specialization also agreed in every degree with the product formula.

Thus the proposed pole exposes a support boundary, not a negative coefficient, for both parameters. These cases favor Wilson’s conjecture but do not settle it in general.
