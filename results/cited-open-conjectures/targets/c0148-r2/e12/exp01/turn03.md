REPORT:

The proposed graph identity is false. Its first failure by source size is at \(k=-1\), \(\rho=(3,2,2,2,1)\). For \(\lambda=(3,2,2,1,1,1)\), the actual degree-8 Schur coefficient is **84**; the graph predicts **85**. This is not a Wilson counterexample.

**Exact certificate.** Here \(F_\rho=q^{26}J_\rho(X;q,q^{-1})/(q-1)^{10}\) and \(D=22\). Number the cells of \(\rho'\) in reading order, in rows of lengths \(1,4,5\). Each vertex is joined to the indicated number of immediately preceding vertices: \((0,1,1,2,3,2,2,3,4,4)\). Direct enumeration by the paper’s superfilling formula (2.5) and, independently, by proper colorings gives:

| Degree-8 coefficient | \(F_\rho\) | \(q^{22}X_H(q^{-1})\) |
|---|---:|---:|
| Monomial of content \(\rho\) | 19 | 19 |
| Monomial of content \(\lambda\) | 122 | 123 |
| Schur coefficient of \(s_\lambda\) | \(122-2(19)=84\) | \(123-2(19)=85\) |

For the first column, each nonattacking superfilling contributes \((-1)^{\mathrm{neg}}q^{26+\mathrm{maj}-\mathrm{coinv}-\mathrm{neg}}\) before exact division by \((q-1)^{10}\). The Schur extraction uses that \(\rho\) covers \(\lambda\) in dominance order and \(K_{\rho,\lambda}=2\). The full actual Schur coefficient is \(q^5(1+q)^4(1+q+q^2)^4\); the graph exceeds it by exactly \(q^8(1+q)^2(1+q+q^2)^2\).

All packed sources through size 9 agreed. Through size 12, 4 of 69 sources failed. At the requested size-18 source \((3^3,2^4,1)\), 27 of 30 dominated targets differed; for \(\lambda=(3^3,2^3,1^3)\) at degree 16, the actual coefficient is **3,154** against **3,155** predicted. Across all 449 source–target pairs, the packed recurrence gave **9,850 positive, 3,248 zero, and no negative** degree coefficients on \(0\le d\le D\). The evidence remains consistent with Wilson’s conjecture but rules out this graph replacement.
