REPORT:
**No counterexample. Both proposed polynomials are identically zero:** \(50!F_{22,7}\bmod 5=0\) and \(49!F_{22,6}\bmod 7=0\). The recurrence certifies these identities independently of the evaluations. The extended screen also found no nonzero value.

| \(p\) | Mark counts \(n\), in order | Exact evaluations per \(n\) | Nonzero | Certified zero polynomial |
|---|---|---|---|---|
| 5 | 7–11 | 661, 330, 110, 22, 2 | 0 | \(n=7,\ldots,10\) |
| 7 | 6–12 | 1849, 1584, 990, 440, 132, 24, 2 | 0 | \(n=6,7\) |

**Certificate.** For a mark set \(S\), write \(n=|S|\), \(s=\sum_{i\in S}x_i\), and \(C_{g,S}=s^2(2g+n-1)!F_g(S)\). Track whether any recurrence path survives modulo \(p\). Start with \(P(0,1)=\mathrm{true}\). For every other state put \(r=2g+n-2\). Set \(P(g,n)\) true exactly when either:

1. \(g>0\), \(p\nmid r\), and \(P(g-1,n)\) is true; or
2. some \(1\le i<n\), \(0\le h\le g\) has \(p\nmid\binom r{2h+i-1}\) and both \(P(h,i)\) and \(P(g-h,n-i)\) true.

These tests track the genus-lowering multiplier \(rs^3/12\) and the unordered-split multiplier \(s\binom r{2h+i-1}\). Thus a false state certifies \(C_{g,S}=0\bmod p\) coefficientwise. Since \(s^2\) is nonzero in the polynomial ring modulo \(p\), the factorial-normalized \(F_g\) also vanishes. Computing the Boolean table through \(g=22\) gives the certified ranges above.

For \(p=5,n=11\) and \(p=7,n=8,\ldots,12\), recurrence paths **do** survive. The zeros there are evaluations in \(\mathbb F_{p^5}\) at distinct inputs with every nonempty subset sum nonzero, not polynomial identities. The minimal-mark hypothesis is ruled out; the wider screen is consistent with the conjecture but does not determine \(\nu_5(D_{22})\) or \(\nu_7(D_{22})\).
