I don’t know an explicit negative coefficient. **Polynomiality itself cannot fail** under the quoted definitions; the open issue in these tests is the sign. The classical tools I’d use are Macdonald’s *Symmetric Functions and Hall Polynomials* (2nd ed., Chapter VI), the Schur alternant, and the Frobenius character formula.

1. **Three-boundary transfers: compute the operator matrix with ordinary Kostka numbers.** Let \(K_{\nu,b}=[x^b]s_\nu\), taken as zero if any component of \(b\) is negative. The useful cancellation is that multiplying \(\Delta(x)\) by the rational prefactor of \(T_i\) gives exactly \(\Delta(x_1,\ldots,t x_i,\ldots,x_4)\). Expanding this alternant gives
   \[
   [s_\eta]D s_\nu
   =\sum_{\sigma\in S_4}\operatorname{sgn}(\sigma)\,
      K_{\nu,b}\sum_{i=1}^4 t^{(\sigma\delta)_i}q^{b_i},
   \qquad b=\eta+\delta-\sigma\delta,
   \]
   omitting terms with invalid \(b\). Thus each entry needs at most 24 ordinary tableau counts and no rational-function expansion in the \(x_i\). The proposed interval restriction is exact: any contributing chain stays between \(\lambda\) and \(\mu\), and its three prefix deficits have at most \(3\cdot4\cdot3=36\) possibilities. At \(t=q^k\) the diagonal eigenvalues are distinct as polynomials: their four exponents are strictly decreasing and recover the partition.

2. **Eight-row rectangle tests: use Schur complementation as an independent check.** Write \(R_{h,\lambda}\) for the proposed constant-term ratio *before* the cell product. Pad \(\lambda\) to nine parts, set \(m=\lambda_1\), and put \(\lambda^\vee=(m-\lambda_9,\ldots,m-\lambda_1)\). The classical alternant identity \(s_\lambda(Z)=(\det Z)^m s_{\lambda^\vee}(Z^{-1})\) gives
   \[
   R_{h,\lambda}=q^{6h-9m}R_{3m-h,\lambda^\vee}.
   \]
   Indeed, \(\det Z=q^9(y_1y_2y_3)^3\), and inversion of all three \(y_i\) preserves \(W\) and the constant term. The proposed \(h=5\) seed must therefore give \(q^3R_{4,(3,2,2,2,1,1,1)}\). There is also an **exact zero control inside the scan**: \(R_{5,(2^7,1)}=q^{12}R_{1,(2,1)}=0\). By Macdonald Cauchy and orthogonality, the latter ratio is proportional to \([s_{(2,1)}]J_{(1^3)}\), which vanishes because \(P_{(1^3)}=e_3=s_{(1^3)}\). These identities check the signed projection, not just its support cutoff.

3. **Large \(k\): obtain the bivariate numerator independently by character Gram matrices.** In degree eight there are only 22 partitions. Frobenius’ formula and (2.1) give the Schur Gram matrix directly:
   \[
   G_{\alpha\beta}=\sum_{\rho\vdash8}
   \frac{\chi^\alpha(\rho)\chi^\beta(\rho)}{z_\rho}
   \prod_{r\in\rho}\frac{1-q^r}{1-t^r}.
   \]
   The characters can be computed by Murnaghan–Nakayama. Subtract from \(s_\mu\) its orthogonal projection onto the span of \(s_\nu\) for \(\nu<\mu\). Schur-to-monomial unitriangularity makes the result exactly \(P_\mu\); multiplying by (1.1) gives the \(B\) needed for the proposed root test. Its binomial formula is valid for \(k>A\): all terms with \(b<j\) have arrived and none with \(b>j\) have. A negative interval must contain an **integer** \(k>A\); conversely, ruling out those windows does not rule out the gaps between them.

The Gram argument also proves the polynomiality claim in every degree. At \(t=q^k,\ q\to1\), the power-sum Gram matrix tends to the positive diagonal matrix with entries \(z_\rho k^{-\ell(\rho)}\). Hence the lower-span projection is regular at \(q=1\), so \(P_\mu\) has no pole there. Every cell factor in (1.1) supplies a factor \(1-q\). Since the specialized Schur numerator is already in \(\mathbb Z[q]\), it is divisible there by \((1-q)^{|\mu|}\). This rules out a denominator obstruction, but neither it nor the exact zero above certifies a sign failure.
