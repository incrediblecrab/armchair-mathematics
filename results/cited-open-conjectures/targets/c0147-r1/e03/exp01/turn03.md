REPORT:
**The proposed family cannot yield a counterexample.** For every \(r,k\ge1\), the normalized coefficient of \(s_{(r+1,r+1,1)}\) for \(\mu=(r+3,r)\) has a subtraction-free formula. It vanishes at \(k=1\); for every \(k\ge2\), its lowest term is \(q^2\) with coefficient \(1\).

Write \([a]=(1-q^a)/(1-q)\), and let \(H^*\) be the product of \([\operatorname{arm}(c)+k(\operatorname{leg}(c)+1)]\) over all cells of \(\mu\) **except** \((1,r+1),(2,1),(1,1)\). The exact Schur coefficient is
\[
q^2[k-1]^2 H^*
\left(
 q[r-1][r+2+2k]
 +[r-1+k]
 +q^{r+k+2}[k]
 +q[r+1][r-1+2k]
\right).
\]
Every factor has nonnegative integer coefficients, including at the boundary \(r=1\), where \([r-1]=0\).

**Derivation.** Let \(H\) be the full cell product and \(A_m=\prod_{i=0}^{m-1}[k+i]/[i+1]\). The two one-cell branching factors, for removing from row 1 and row 2 respectively, are
\[
B=\frac{[2+2k][r+3+k][k][3]}{[3+k][r+2+2k][2+k]},
\qquad T=\frac{[k][r]}{[r-1+k]}.
\]
Combining all four Vandermonde terms \(M_{21}+M_{00}-M_{11}-M_{20}\), the Schur coefficient divided by \(H\) is
\[
B\left(\frac{A_1^2}{A_2}-1\right)
+T\frac{A_2^2-A_1A_3}{A_4}
+1-\frac{A_1A_2}{A_3}.
\]
Multiplying by the three omitted cell factors \([2+k][r-1+k][r+2+2k]\) gives exactly \(q^2[k-1]^2\) times the parenthesis in the certificate. Symbolic cancellation gave zero residual with \(q,q^k,q^{r-1}\) treated as independent, so the identity covers the entire family, not just sampled parameters.

As an independent check, orthogonalization under (2.1) agreed for \(r=1,2,3\) at \((q,k)=(2,1),(2,2),(3,3)\). This rules out the specified displacement family as a source of negative coefficients; it does not settle Haglund’s conjecture for other pairs.
