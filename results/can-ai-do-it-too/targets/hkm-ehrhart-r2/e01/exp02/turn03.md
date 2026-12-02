REPORT:

**Conjecture 4.10(i) is false.** Take \(G=K_{16}\) with a perfect matching deleted, i.e. the complete multipartite graph of type \((2,2,2,2,2,2,2,2)\). Exactly **11 of its 15 Ehrhart roots** lie on \(R\).

An exact certificate is obtained by setting \(F(y)=i^{-15}H_G(-\tfrac12+iy)\). At \(y=\tfrac58\),
\[
(F')^2-FF''=
-\frac{17755638562383814277651779054440389159224729}
       {206727796417566118940785181036416002844262400}<0.
\]
This is impossible for a real-rooted polynomial: away from its roots \(\rho_j\), the expression equals \(F(y)^2\sum_j(y-\rho_j)^{-2}\), and the inequality extends to the roots by continuity.

**Reconstruction from the graph.** For \(m=0,\ldots,15\), I counted lattice points by
\[
H_G(m)=\sum_{h=0}^m [u^hv^h]
\left(\sum_{\substack{a,b\in\mathbb Z\\|a|+|b|\le m}}
u^{a_++b_+}v^{a_-+b_-}\right)^8,
\qquad a_\pm=\max(\pm a,0).
\]
Here \(h\) is the common positive and negative mass. Both \(h\le m\) and each part’s absolute mass \(b_j\le m\) are necessary since they hold on every scaled edge generator. They suffice: by Hall’s theorem the deficiency when pairing opposite units across parts is \(\max(0,\max_j b_j-h)\), since only units confined to one part can have a deficiency. Each unmatched pair can be routed through another part using two edges instead of one. The resulting 16 counts give the degree-15 polynomial
\[
H_G(s)=\sum_{k=0}^{15}
\left[\binom{15}{k}^{\!2}-16\binom{13}{k-1}\right]\binom{s+15-k}{15},
\]
with out-of-range lower indices interpreted as zero in the bracket.

**Full scan.** Exact Sturm counts found the following failures. Every listed case had exactly four roots off \(R\); every other tested case had none.

| \(N\) | Number \(r\) of deleted matching edges giving failure |
|---:|:---|
| 16 | 8 |
| 17 | none |
| 32 | 11–16 |
| 33 | 13–16 |
| 64 | 15–32 |
| 65 | 17–32 |

The predicted collision is genuinely off-center: at \(N=16\), the real interpolation in \(r\) has a unique collision parameter between \(7\) and \(8\), isolated in \((3615/512,\,7231/1024)\). The integer case \(r=8\) already supplies the counterexample. It also rules out (ii) for this parent, since Definition 2.2 requires both polynomials to have all roots on \(R\).
