**I know of no explicit counterexample from the older literature. The two-column search can be ruled out analytically:** the recurrence in the question gives nonnegative coefficient tails for every proposed cover, in fact for all finite \(0<\sigma<\tau\) in that family. The dominance-branch and nonreal-root searches remain open. For the branch search, ordinary symmetric-group characters give an exact derivative test without computing Jacks over dual numbers.

**1. Two columns: Jack hook evaluation and Chu–Vandermonde.** The classical ingredients are Stanley’s *Some combinatorial properties of Jack symmetric functions* (1989), Macdonald’s *Symmetric Functions and Hall Polynomials* (2nd ed., 1995), and the terminating Chu–Vandermonde identity. The following tail calculation is a deduction from the supplied recurrence, not a theorem I am attributing to those sources.

Write \(\alpha=1/\tau,\ \beta=1/\sigma,\ \delta=\beta-\alpha\), and \(H_i(\alpha)=P_{\lambda_i}(\mathbf1;1/\alpha)\). In the expansion \(B_i(\tau)=\sum_j Q_{ij}B_j(\sigma)\), put \(m=d-2i,\ r=i-j\). Then, with rising factorials,
\[
Q_{ij}=\frac{H_j(\beta)}{H_i(\alpha)}
 \frac{(m+2r)!}{m!}
 \frac{(\delta)_r}{r!(m+\alpha+1)_r(m+\beta+r)_r}.
\]
One way to verify the formula is to write the monic matrix from the recurrence as
\[
K^\alpha_{i,i-r}=\frac{(m+2r)!}{m!\,r!(m+\alpha+1)_r}.
\]
The corresponding entry of \((K^\beta)^{-1}\) is
\(\frac{(-1)^r(m+2r)!}{m!\,r!(m+\beta+r)_r}\); multiplying the two matrices reduces to Chu–Vandermonde. Evaluation at \(\mathbf1\) gives \(\sum_jQ_{ij}=1\).

The decisive check is **between neighboring rows**, not just positivity of \(Q\). For \(j<i\), the Jack hook evaluation gives
\[
\frac{Q_{ij}}{Q_{i-1,j}}
=\frac{i(n-d+i)}{(n+\alpha-i+1)(d-i+\alpha+1)}
 \left(1+\frac{(\delta-1)(m+\alpha+1)}{r(m+\beta+r)}\right).
\]
For \(0<\delta\le1\), the prefactor is less than one since \(2i\le d\), and the parenthesis is at most one. Thus row \(i\) loses mass at every old index \(j<i\) and gains it at \(i\). In particular the requested exact tail is
\[
\sum_{j\ge k}(Q_{ij}-Q_{i-1,j})
=\sum_{j<k}(Q_{i-1,j}-Q_{ij})\ge0.
\]
For \(\delta>1\), subdivide \([\alpha,\beta]\) into steps of length at most one: each step expands an adjacent difference as a nonnegative sum of adjacent differences, so their composition does too. This certifies membership throughout the proposed two-column grid without an LP.

**2. Dominance branches: Frobenius characters give the derivative directly.** Macdonald’s power-sum scalar product and the classical Frobenius character formula apply in the proposed stable degree \(n=d\). For \(\nu\) strictly dominated by \(\lambda\), set
\[
g_{\lambda\nu}=\sum_{\rho\vdash d}
 \frac{\ell(\rho)}{z_\rho}\chi^\lambda(\rho)\chi^\nu(\rho).
\]
Then \(\left.\partial_t P_\lambda(x;t)\right|_{t=1}=\sum_{\nu\lhd\lambda}g_{\lambda\nu}s_\nu(x)\). Indeed, differentiating the power-sum weight \(z_\rho t^{-\ell(\rho)}\) gives the negative of the displayed character pairing; differentiating Jack orthogonality reverses that sign, and monic triangularity removes the other polynomial-derivative term. Consequently, writing \(b_\nu=s_\nu/s_\nu(\mathbf1)\), the **normalized** derivative is
\[
B'_\lambda(1)=\sum_{\nu\lhd\lambda}g_{\lambda\nu}
 \frac{s_\nu(\mathbf1)}{s_\lambda(\mathbf1)}(b_\nu-b_\lambda).
\]
This gives the proposed LP its exact right-hand side using only character tables and hook-content dimensions. Brylawski’s *The lattice of integer partitions* (1973) supplies the dominance-cover structure; the Littlewood–Richardson rule supplies the product columns. I do not have a separating functional for these branches.

**3. Three variables: Newton sums, Jacobi–Trudi, and Sturm isolation.** There is no need to construct the nonreal roots numerically. For \(\lambda=(a,b,c)\), put \(A=a-c,\ B=b-c\), and let \(p_0=3\). The source and target polynomials follow from two short identities:
\[
\frac{m_\lambda}{m_\lambda(\mathbf1)}
 =\frac{e_3^c}{6}(p_Ap_B-p_{A+B}),\qquad
s_\lambda=e_3^c(h_Ah_B-h_{A+1}h_{B-1}),\quad h_{-1}=0.
\]
The first averages over the six ordered assignments of three roots, so it remains valid for repeated parts. Newton’s identities and \(\sum h_kz^k=(1-e_1z+e_2z^2-e_3z^3)^{-1}\) then give rational polynomials in \(v\); the Schur normalizer is \((a-b+1)(a-c+2)(b-c+1)/2\). Classical Sturm isolation suffices. **Test isolated roots as well as open intervals** if ruling out a parameter choice: the weak source inequalities can hold at a common boundary point even when neither adjacent interval is feasible. I do not know a value of \(v\) passing the source tests and failing a target.
