REPORT:

**Conjecture 4 is false.** Take \(n=5\), \(\sigma=1\), \(\tau=3/2\), and the dominance cover \(\lambda=(3,2)\succ\mu=(3,1,1)\). For its normalized Jack difference \(D(t)\), the separator below gives **\(L(D(3/2))=-24/323\)**.

Write \(S_\rho=s_\rho/s_\rho(\mathbf1_5)\). Specify \(L\) on the degree-five normalized Schur basis by
\[
\begin{array}{c|rrrrrrr}
\rho &(5)&(4,1)&(3,2)&(3,1,1)&(2,2,1)&(2,1,1,1)&(1^5)\\ \hline
L(S_\rho)&358&345&336&336&336&336&0 .
\end{array}
\]

**Exact target calculation.** In this basis order, the coordinate vectors are
\[
D'(1)=\frac{(0,0,-715,848,25,-160,2)}{1050},\qquad
D(3/2)=\frac{(0,0,3500,-3318,25,-208,1)}{4522}.
\]
These can be reproduced directly from (2.8)–(2.10): form the Schur Gram matrix
\[
H_{ab}(t)=\sum_{\eta\vdash5}
\frac{\chi^a(\eta)\chi^b(\eta)}{z_\eta}\,t^{-\ell(\eta)},
\]
orthogonalize the Schurs starting at \((1^5)\) and working backwards in the displayed order, then normalize each resulting polynomial at \(\mathbf1_5\) before subtracting. The separator has \(L(D(1))=0\) and \(L(D'(1))=-16/25\), so \(25L/16\) gives the requested slope \(-1\). The first successful dyadic parameter is **\(k=1\)**: \(L(D(2))=0\), whereas \(L(D(3/2))=-336/4522<0\).

**Full semiring certificate.** The table gives all 25 degree-five products \(G\) of normalized Schurs and Schur cover differences containing at least one difference, grouped by factor degrees. Scores are multiplied by 25 to make them integers.

| Factor degrees | \(25L(G)\), with multiplicities |
|---|---|
| \(1+1+1+2\) | \(84\) |
| \(1+1+3\) | \(84,144\) |
| \(1+2+2\) | \(0,84\;(\times2)\) |
| \(1+4\) | \(0,96,246,336\) |
| \(2+3\) | \(0\;(\times2),84\;(\times5),144\;(\times2)\) |
| \(5\) | \(0\;(\times3),225,325,8400\) |

To reproduce the scores, only three ordinary Schur coefficients of each product are needed:
\[
L(G)=336G(\mathbf1_5)+2772[s_{(5)}]G+2016[s_{(4,1)}]G-336[s_{(1^5)}]G.
\]
The table is sufficient because all generators are homogeneous, non-cover differences telescope into cover differences, and pure products evaluate to \(1\) at \(\mathbf1_5\), so they cannot occur with positive weight in a representation of \(D(3/2)\), which evaluates to zero there.

No degree-four cover was separated to first order, and the degree-five one-row cover also survived the full product test. The obstruction occurs at \((3,2)\succ(3,1,1)\): its positive \((1^5)\)-coordinate is small, but the separator detects it while remaining nonnegative on every admissible product.
