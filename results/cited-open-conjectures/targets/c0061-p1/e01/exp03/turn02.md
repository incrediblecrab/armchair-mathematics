REPORT:

**The block-power hypothesis is confirmed, and Stanley’s finite-variable positivity conjecture is false.** In exactly 19 variables, take \(\lambda=(36,34,\ldots,2,0)\) and \(\mu=(20,18^{17},16)\), where \(18^{17}\) means 17 copies of 18. The exact certificate is
\[
[t^{147}s_\mu]P_\lambda(x;-t)=-109.
\]

For reproducibility, let \(p(t)=[s_\mu]P_\lambda(x;-t)\) and \(\delta=(18,17,\ldots,0)\). Multiplying the given symmetrization by the Vandermonde gives
\[
p(t)=[x^{\mu+\delta}]\operatorname{Alt}\!\left(x^\lambda\prod_{i<j}(x_i+t x_j)\right).
\]
The computation selected \(x_i\) on an edge set \(E\) and \(t x_j\) on all other pairs. Each selection contributes at degree \(171-|E|\), with the sign of the permutation sorting its exponent vector into \(\mu+\delta\), or zero if no such permutation exists. The resulting coefficients in degrees 144 through 168, in order, were
\[
(1,37,52,-109,72,2,3,10,9,8,8,8,7,6,6,6,5,4,4,4,3,2,2,2,1),
\]
with all other coefficients zero. Thus \(p(1)=153\) and \(p(-1)=193\).

For every \(k\ge1\), take \(N=19k\), \(\lambda=2\delta_N\), and concatenate the stated \(\mu\)-blocks with shifts \(38(k-b)\), \(b=1,\ldots,k\). Within each block the \(\lambda\)-minus-\(\mu\) prefix difference is \(r(19-r)-2>0\) for \(1\le r<19\), and it is zero at the boundary. Proposition 4.5(1) therefore factors the Schur coefficient into \(k\) block coefficients. A common shift \(h\) multiplies both the Hall–Littlewood and Schur polynomials in 19 variables by \((x_1\cdots x_{19})^h\), so each factor is exactly \(p(t)\). Consequently the odd-degree coefficient sum is
\[
\frac{153^k-193^k}{2}<0.
\]
It equals \(-20,-6920,-1803740\) for \(k=1,2,3\) and is asymptotic to \(-193^k/2\). No subsequence is needed.
