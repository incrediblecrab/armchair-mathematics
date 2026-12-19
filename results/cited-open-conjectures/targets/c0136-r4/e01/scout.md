I don’t know an explicit counterexample. The Liu–Xu \(n\)-point recursion does give an exact restriction on the search: **in each of the three resonant tests, no tuple with fewer than the proposed number of marks can exhibit excess.** Thus a hit would identify the required witness length exactly.

**Paired exponents — Witten–Kontsevich and DVV.** The connected genus-\(g\) descendant potential \(\mathcal F_g\) gives a useful independent check on a labeled DVV computation. For the proposed family, the integral is
\[
(j!)^2(m-2j)!\,[t_{d-p}^{\,j}t_d^{\,m-2j}t_{d+p}^{\,j}]\,\mathcal F_g.
\]
The factorials matter here: in **all three** proposed \((p,m)\) cases, the multiplier is divisible by \(p\) at \(j=0\) but is a \(p\)-adic unit at every \(j>0\). Comparing raw potential coefficients instead of integrals could therefore produce a spurious excess precisely in the all-equal case. In direct DVV, the tuples can be cached sorted, but equal choices of a mark in a merge must still be counted with multiplicity.

**Resonant weights — an integral form of the Liu–Xu recursion.** Write \(S=\sum x_i\), \(r=2g+n-1\), and \(A_{g,n}=r!S^2F_{g,n}\). With the usual unstable convention \(A_{0,1}=1\), rescaling the ordinary connected recursion gives
\[
A_{g,n}=\frac{(r-1)S^3}{12}A_{g-1,n}
+\frac S2\sum_{I\sqcup J=[n]}\sum_{h=0}^g
\binom{r-1}{2h+|I|-1}A_{h,I}A_{g-h,J},
\]
over ordered nonempty splits, omitting the first term for \(g=0\). Thus \(A\) has \(p\)-integral coefficients for \(p\ge5\), even when a **subset** weight sum vanishes modulo \(p\). For stable \((g,n)\), \(S^2\) is primitive modulo \(p\), so \(r!F_{g,n}\) also has \(p\)-integral coefficients.

This gives both a pruning rule and the precise modular test, since each proposed **total** weight is a unit:

| \((g,n,p)\) | Denominator exponent at any smaller mark count is at most \(\nu_p((r-1)!)\) | Weighted sum exhibits excess iff |
|---|---:|---|
| \((10,6,5)\) | 4 | \(A_{10,6}(\mathbf w)\not\equiv0\pmod5\) |
| \((20,11,5)\) | 10 | \(A_{20,11}(\mathbf w)\not\equiv0\pmod{25}\) |
| \((21,8,7)\) | 6 | \(A_{21,8}(\mathbf w)\not\equiv0\pmod7\) |

In particular, testing only modulo \(5\) in the middle row can miss a hit: \(\nu_5(50!)=12\), while the prediction is \(10\).

**Deficit search.** The same bound saves work without assuming the conjecture. At \((g,p)=(12,7)\), lengths \(n\le4\) cannot attain exponent \(4\), since \(\nu_7(27!)=3\). At \((15,11)\), lengths \(n\le3\) cannot attain exponent \(3\), since \(\nu_{11}(32!)=2\). Start the witness searches at lengths **5** and **4**, respectively.

For an independent classical check on a weighted hit, the **ELSV formula** identifies \(F_{g,n}(\mathbf w)\) with the leading coefficient in \(t\) of the normalized connected single Hurwitz number with profile \(t\mathbf w\). Its powers range from \(t^{2g-3+n}\) to \(t^{3g-3+n}\), so after removing the lowest power, \(g+1\) exact samples suffice. This checks the weighted sum without using the resonant recursion divisor; it does not replace extracting an eligible tuple and its reduced fraction.
