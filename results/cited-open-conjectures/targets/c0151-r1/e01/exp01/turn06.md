REPORT:

**No counterexample exists in the proposed family.** For every \(r,b\ge1\) and every positive integer cycle-weight tuple \(a\), including asymmetric tuples, the exact certificate below gives \(D\le0\). This rules out the hypothesis, not counterexamples among other graphs.

All 52,631 quotient tests had \(D<0\). The closest to zero was \(r=1,\ b=65536,\ a=(32890,65536,32646,1,1)\), with the exact enclosure
\[
-\frac{28015658}{10^{12}}\le \frac D{n^2}\le-\frac{28015657}{10^{12}}.
\]
Thus restoring small cells approached equality from below. The following computation rules out crossing it between sampled points.

**Reduction.** Write \(N=\sum_i a_i\), \(e=\sum_i a_i a_{i+1}\) with indices modulo five, and \(c=(r+1)/(r+2)\). The clique number is exactly \(r+2\): a maximum clique uses one vertex from each ordinary part and two adjacent cycle cells. Set
\[
L=\frac{N^2-4e}{3},\qquad C=J_5-A(C_5),\qquad W=\operatorname{diag}(\sqrt{a_i}),\qquad H=WCW.
\]
It suffices to certify \(s^-(H)\le L\), where \(s^-\) sums squared negative eigenvalues. Indeed, \(J_n-A(G)\) is block diagonal, with ordinary blocks \(J_b\) and a cycle block whose nonzero spectrum is that of \(H\). Rank-one interlacing therefore bounds the positive energy of \(A(G)\) *other than its largest eigenvalue* by \(s^-(H)\). For a unit Perron vector \(x\), Cauchy–Schwarz and Motzkin–Straus give \(\lambda_1^2\le4m\sum_{ij\in E}x_i^2x_j^2\le2mc\). Finally, exact expansion gives
\[
cn^2-2m=\frac32 L+\frac{r(N-2b)^2}{2(r+2)}.
\]
Once \(0\le s^-(H)\le L\), the fact that \(c\ge2/3\) gives \(s^+(G)\le2mc+L\le c^2n^2\), as required.

**Exact certificate for \(s^-(H)\le L\).** Put \(h=\sum_i a_i a_{i+2}\). Two computable upper bounds on \(s^-(H)\) are
\[
U_*=\frac{\sum_i a_i^2}{16}+\frac e{80}+\frac{2h}{25},
\qquad
U_k=uv+\frac{t(A+B+u+v)}4,
\]
where \((A,B,u,t,v)=(a_k,a_{k+1},a_{k+2},a_{k+3},a_{k+4})\).

For the first bound, the positive-semidefinite magnitude \(K\) of the negative part of \(C\) has entries \((2\alpha,\alpha^2,-1)/5\) on the diagonal, cycle edges, and remaining pairs, respectively, with \(\alpha=(\sqrt5-1)/2\). Thus \(H\succeq-WKW\), and squaring those entries gives \(s^-(H)\le\operatorname{tr}((WKW)^2)\le U_*\).

For \(U_k\), subtract from \(C\) the Gram matrix of \(e_1,e_2,e_1,(e_1+e_2)/2,e_2\) and an additional \(1/2\) on the \(t\)-diagonal. Switching signs at \(u,v\) leaves a star centered at \(t\) with edge weights \(1/2\), plus the edge \(uv\) of weight \(1\). After weighting by \(W\), this residual has at most two eigenvalues of each sign: deleting \(t\) leaves just one edge. Its trace is zero and its Perron root dominates every negative magnitude. Hence its negative squared energy is at most half its squared trace sum, namely \(U_k\). Subtracting a positive-semidefinite matrix could only have increased the negative energy.

The table is a reproducible polynomial certificate that **at least one** of these upper bounds is at most \(L\). Define \(M=L-U_*\), \(R_k=L-U_k\), and \(S_0=R_0-(a_0+a_2-a_1-a_4)^2/3\). For a decreasing weight order \(p\), substitute \(a_{p_i}=\sum_{j=i}^4 z_j\); then \(z_j\ge0\) and \(z_4>0\). Write \(Z=z_0+z_1+z_2+z_3\). Rotation and reflection leave just the 12 orders listed. Exact expansion gives **no negative monomial coefficient** in any row.

| Decreasing order \(p\) | Polynomial with nonnegative coefficients |
|---|---|
| 02134, 02314, 02341, 02431 | \(M\) |
| 01234, 01324, 01342 | \(z_4M+ZR_0\) |
| 02413 | \(z_4M+ZR_4\) |
| 02143 | \(125z_4M+69z_3R_0\) |
| 01243 | \(2000z_4M+(165z_0+330z_1+783z_2+1236z_3)R_0\) |
| 01423 | \(2000z_4M+(165z_0+330z_1+3821z_2+1236z_3)S_0\) |
| 01432 | \(13000z_4M+(2900z_0+2145z_1+23740z_2+1821z_3)S_0+5935z_3R_0\) |

If every upper bound exceeded \(L\), then \(M\) and all \(R_k\) would be negative, as would \(S_0\le R_0\). Since the coefficient of \(M\) is strictly positive in every row, the applicable polynomial would be negative. This contradicts the exact coefficient check and proves the family-wide bound.
