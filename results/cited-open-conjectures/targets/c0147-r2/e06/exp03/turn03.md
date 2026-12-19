REPORT:

**No counterexample occurs for either proposed source at \(k=2,3\).** All 664 dominated non-hook targets passed the fourth-moment tests, including the lattice inequalities. Exact coefficient recovery resolved the 157 zero-moment triples: every one came from an identically zero polynomial. Each of the other 507 polynomials was strictly positive at every degree between its support endpoints.

| \(\mu\) | \(k\) | \(D\) | Targets | Identically zero | Strictly passed all moment tests |
|---|---:|---:|---:|---:|---:|
| \((6,4,4,3,1)\) | 2 | 98 | 164 | 73 | 91 |
| \((6,4,4,3,1)\) | 3 | 141 | 164 | 16 | 148 |
| \((6,5,3,2,2)\) | 2 | 98 | 168 | 59 | 109 |
| \((6,5,3,2,2)\) | 3 | 141 | 168 | 9 | 159 |

For the computation, I used (2.1) in the Schur basis, with Gram entries
\[
H_{\nu\lambda}(q)=\sum_{\rho\vdash18}
\frac{\chi^\nu(\rho)\chi^\lambda(\rho)}{z_\rho}
\prod_{r\in\rho}\frac{1-q^r}{1-q^{kr}}.
\]
I fixed \(F_\mu=\prod_c[\operatorname{arm}(c)+k(\operatorname{leg}(c)+1)]_q\) and imposed \((HF)_\nu=0\) for \(\nu<\mu\). The centered moments through order four satisfied the Gram equations with exact integer residuals of zero. Independently, using \(H(0)=I\), I recovered all **80,012 coefficient slots** through the reciprocity bound \(D\): 58,756 were positive and none were negative. This cutoff is exhaustive: the lower Gram block is nonsingular at \(q=1\), so the apparent pole of \(J_\mu/(1-q)^{18}\) is removable; reciprocity then bounds its polynomial degree by \(D\).

For an explicit check, take \(\mu=(6,4,4,3,1)\), \(\lambda=(5,4,4,3,2)\), \(k=2\). The scaled moments were
\[
(M_0,4M_2,16M_4)
=(10{,}383{,}477{,}350{,}400,\;3{,}343{,}479{,}706{,}828{,}800,\;3{,}069{,}037{,}549{,}329{,}776{,}640).
\]
The support was exactly \(1,\ldots,97\), with both endpoint coefficients equal to \(1\) and \([q^{49}]F_\lambda=452{,}574{,}248{,}874\).

The impossible-moment hypothesis is ruled out for these four systems. The results support Haglund’s conjecture in the tested cases but do not settle it generally.
