REPORT:

**None of the three diagonal integrals is a counterexample.** I computed the normalized Liu–Xu recursion at all ones over exact rationals, then restored the factor \(\exp(pt/24)\) before extracting the genus-\(g\) coefficient \(S=F_g(1,\ldots,1)\).

| \(p\) | Diagonal integral tested | \(\nu_p(S)\) | \(p^{p-1}S\bmod p\) | \(p^{p+1}S\bmod p\) |
|---:|---|---:|---:|---:|
| 7 | \(\langle\tau_{10}^{7}\rangle_{22}\) | \(-6\) | 2 | 0 |
| 11 | \(\langle\tau_{16}^{11}\rangle_{56}\) | \(-10\) | 6 | 0 |
| 13 | \(\langle\tau_{19}^{13}\rangle_{79}\) | \(-12\) | 9 | 0 |

In each case, the Minkowski bound makes every coefficient \(p\)-integral after scaling by \(p^{p+1}\). Every nondiagonal degree tuple has a cyclic orbit of size \(p\) with equal coefficients, so its orbit contributes zero modulo \(p\). The last column is therefore the exact residue of the scaled **diagonal integral**, ruling out denominator exponent \(p+1\).

In fact, the pruning bound in the notes gives a sharper conclusion: since \(2g+p-1=p^2+1>p^2\), scaling by \(p^p\) already makes every \(p\)-mark coefficient \(p\)-integral. The same orbit argument applies at that scale, and \(\nu_p(S)=1-p\) gives \(p^pS\equiv0\pmod p\). Thus the three diagonal denominator exponents are **at most \(6,10,12\)**, respectively. This rules out the proposed diagonal search; it does not determine \(\nu_p(D_g)\), which also depends on other integrals.
