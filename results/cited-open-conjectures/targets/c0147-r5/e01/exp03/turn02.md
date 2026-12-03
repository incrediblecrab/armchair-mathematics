REPORT:

No fourth-moment obstruction exists in the specified family. The exact scan covered **404** triples \((r,k,\lambda)\): **401** passed every inequality strictly, and the other **3** have identically zero Schur coefficient. No counterexample was found.

| \(r\) | Targets per \(k\) | Strict passes at \(k=3\) | Strict passes at \(k=4\) |
|---:|---:|---:|---:|
| 3 | 48 | 47 | 48 |
| 4 | 66 | 65 | 66 |
| 5 | 88 | 87 | 88 |

I formed the Schur Gram matrix from (2.1) using symmetric-group characters, included the normalized cell product from (1.1), and verified the resulting moment vectors by exact integer substitution into the differentiated orthogonality equations. Among the 401 nonzero cases, the sharp bounds observed were
\[
\min\frac{C_0C_4}{C_2^2}=\frac{39235557}{13894445}>\frac{14}{5},
\qquad
\max\frac{4C_4}{D^2C_2}=\frac{2741581}{28529235}<\frac1{10}.
\]
Both extrema occur at \(r=k=3\): the minimum at \(\lambda=(4,1^{12})\), the maximum at \(\lambda=\mu=(4,3,3,3,2,1)\). Thus neither the determinant test nor the support bound came close to failure.

The three zero cases are exactly \(k=3,\lambda=(1^{|\mu|})\). To see why they vanish in **every** degree, (2.1) gives, for homogeneous \(f\) of degree \(n\),
\[
[s_{(1^n)}]f
=\left\langle f,\sum_{a+b+c=n}q^{b+2c}e_a e_b e_c\right\rangle_{q,q^3},
\]
since the alphabet multiplier \(1+q^j+q^{2j}\) cancels the power-sum norm factor \((1-q^j)/(1-q^{3j})\). Each product \(e_a e_b e_c\) has monomial exponents at most three, so triangularity puts the sum in the span of \(P_\nu\) with \(\nu_1\le3\). It is therefore orthogonal to \(P_\mu\), since \(\mu_1=4\).

This rules out the proposed moment obstruction for all six parameter choices. It does **not** certify the individual \(q\)-coefficients of the 401 nonzero polynomials or settle Haglund’s conjecture.
