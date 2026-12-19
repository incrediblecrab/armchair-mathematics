REPORT:
**No counterexample: none of the 14 Schur components that vanish at \(q=1\) survives at \(q=2\). In fact, all 14 vanish identically in \(q\).** This rules out the proposed witness for every specified \((\mu,m,\lambda)\), but does not prove Wilson’s conjecture.

| \(\mu\) | \(m=-k\) | Strict targets | \(C_\lambda(1;m)>0\) | \(C_\lambda(1;m)=0\) | \(C_\lambda(1;m)<0\) |
|---|---:|---:|---:|---:|---:|
| \((4^3,1^3)\) | 1 | 47 | 40 | 7 | 0 |
| \((4^3,1^3)\) | 2 | 47 | 47 | 0 | 0 |
| \((4^4,1^3)\) | 1 | 87 | 80 | 7 | 0 |
| \((4^4,1^3)\) | 2 | 87 | 87 | 0 | 0 |

I computed the \(q=1\) values by horizontal-strip branching, multiplication by the integral factor in (1.1), Kostka inversion, and exact interpolation from \(m=-1,\ldots,-(n+1)\). For each zero, I separately interpolated \([s_\lambda]J_\mu(2,t)\) at \(t=2,\ldots,B+2\), with \(B=39,58\) respectively. All gave exactly zero at \(t=1/2\).

**Certificate of identical vanishing.** For either \(r\), the seven zeros and the diagonal \(\mu\) are the first eight partitions in descending lexicographic order in the dominance ideal. Seven of those eight begin with \(r-1\) fours. Removing each leading four by branching has weight \(1\), reducing their monomial coefficients in \(P_\mu\) to coefficients in \(P_{(4,1^3)}\). These have at most a simple pole along \(qt=1\): the hook’s integral factor has a simple zero there, and its integral form is polynomial. The eighth target, \((4^{r-2},3^3,1^2)\), reduces to the exact coefficient
\[
[m_{(3^3,1^2)}]P_{(4,4,1^3)}
=\frac{(1+q)(1+q+q^2)(1-t)^2}{(1-qt)(1-q^2t)},
\]
also with only a simple pole. The **original** integral factor for \((4^r,1^3)\) has a double zero along \(qt=1\). Thus all eight integral monomial coefficients vanish at \(t=q^{-1}\); triangular Kostka inversion gives the same eight Schur zeros. The seven strict zeros are therefore structural, not cancellations specific to \(q=1\).
