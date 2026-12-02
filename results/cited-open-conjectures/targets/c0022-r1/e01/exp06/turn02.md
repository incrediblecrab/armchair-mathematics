REPORT:

**No counterexample occurs in any of the six families.** For every admissible parameter and diameter, \(i=d\) is the unique maximizer in (2). This rules out these families, not counterexamples elsewhere.

The exact certificate comes from subtracting consecutive instances of the cosine recurrence (7). Writing \(h_i=u_{i-1}-u_i\), the trial differences \(h_i=\rho^{i-1}\) satisfy the resulting recurrence precisely when
\[
k-\theta=b_{i-1}+c_i-\frac{c_{i-1}}{\rho}-\rho b_i
\qquad(1\le i\le d).
\]
Substitution of the intersection numbers gave the following values, independent of \(i\), with \([s]_q=(q^s-1)/(q-1)\).

| Family | \(\rho\) | \(k-\theta\) |
|---|---:|---:|
| Hamming \(H(d,a)\) | \(1\) | \(a\) |
| Johnson \(J(n,m)\) | \(1\) | \(n\) |
| Grassmann \(J_q(n,m)\) | \(q^{-1}\) | \([n]_q\) |
| Symplectic dual polar \(C_r(q)\) | \(q^{-1}\) | \(q^r+1\) |
| Hyperbolic dual polar \(D_r(q)\) | \(q^{-1}\) | \(q^{r-1}+1\) |
| Half-spin of \(D_r(q)\) | \(q^{-2}\) | \([2r-2]_q\) |

These are the differences for **\(\theta_1\)**: the differenced recurrence is tridiagonal with positive off-diagonal entries, so after a diagonal shift it has a unique positive eigenvector up to scale. Lemma 2.1 says the \(\theta_1\) differences are positive. Normalizing by \(h_1\) therefore gives
\[
S_i=\sum_{h=0}^{i-1}\rho^h.
\]
Since \(0<\rho\le1\), the average \(S_i/i\) is positive and nonincreasing. Thus \(R_i=i/(S_i/i)\) is **strictly increasing**, even when \(\rho=1\).

As an independent diameter-five check, extracting \(\theta_1\) from each radial characteristic polynomial and evaluating (7) gave \(R_5=5\) for \(H(5,3)\) and \(J(12,5)\); \(R_5=400/31\) for \(J_2(12,5),C_5(2),D_5(2)\); and \(R_5=6400/341\) for the half-spin graphs of \(D_{10}(2)\) and \(D_{11}(2)\).
