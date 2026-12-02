I know of no explicit counterexample. The strongest reduction I can justify is for the **\(k=2\) support-boundary test**: the two proposed tails require only **three residual partitions in total**. The following tests use classical results and give exact coefficients, not numerical sign estimates.

1. **Short dominance interval: Macdonald’s difference operator and the Weyl alternant.** A way to avoid rational functions in the four \(x_i\) is to use \(\Delta D=\sum_i(T_{t,i}\Delta)T_{q,i}\). Put \(\delta=(3,2,1,0)\). For each interval partition \(\sigma\), the matrix entry needed from \(m_\rho\) is
   \[
   [x^{\sigma+\delta}]\Delta Dm_\rho
   =\sum_{\substack{w\in S_4\\
       \gamma=\sigma+\delta-w\delta\ \text{is a rearrangement of }\rho}}
      \operatorname{sgn}(w)\sum_i q^{\gamma_i}t^{(w\delta)_i}.
   \]
   The same sum with the inner weight replaced by \(1\) gives \([s_\sigma]m_\rho\). Thus at most 24 permutation checks per matrix entry suffice for both the triangular solve and the final Schur extraction. Specializing first is safe: the exponents \(\rho_i+k(4-i)\) are strictly decreasing, so distinct partitions have distinct eigenvalues. The final normalization multiplier is \(\prod_{c\in\mu}[\operatorname{arm}(c)+k(\operatorname{leg}(c)+1)]_q\), where \([r]_q=(1-q^r)/(1-q)\).

2. **Support boundary: Macdonald’s horizontal-strip branching and Berele–Regev’s hook-Schur factorization.** Write \(F=J_\mu[x+y-z;q,q^2]/(1-q)^{|\mu|}\). Every nonzero residual \(\nu\) is contained in \(\mu\) and has width at most two, hence lies in \(\eta=(2,2,2,2,1)\). Degree nine in \(z\) forces \(\nu=\eta\); degree eight allows only \((2,2,2,2)\) and \((2,2,2,1,1)\), obtained by deleting a corner. No smaller residual is needed. Indeed, writing \(F=(x-z)(y-z)\sum_h(-z)^hH_h(x,y)\) gives exactly
   \[
   H_7=-[z^9]F,\qquad H_6=[z^8]F+(x+y)[z^9]F.
   \]
   For either tail the requested Schur coefficient is \([x^u y^{v-1}](x-y)H_h\), by the two-variable alternant. In particular, testing \((6,5,1^6)\) using degree eight alone would omit the degree-nine correction.

3. **Unbounded \(k\): Frobenius characters and Sturm’s theorem.** An independent route to all three bivariate numerators \(B\) uses only the paper’s scalar product. In the Schur basis its Gram matrix is
   \[
   G_{\rho\sigma}=\sum_{\tau\vdash9}
   \frac{\chi^\rho(\tau)\chi^\sigma(\tau)}{z_\tau}
   \prod_{r\in\tau}\frac{1-q^r}{1-t^r},
   \]
   with characters computable by Murnaghan–Nakayama. Schur-to-monomial unitriangularity lets one write \(P_\mu=s_\mu+\sum_{\rho<\mu}a_\rho s_\rho\) and solve \(\sum_{\rho<\mu}a_\rho G_{\rho\sigma}=-G_{\mu\sigma}\) for \(\sigma<\mu\). One solve gives all three targets; multiplying by the cell product gives \(B\). For each fixed threshold offset, Sturm isolation applied to the proposed binomial sum then makes the large-\(k\) sign test exact. A nonnegative result there rules out **those windows**, not degrees between them.

One exact positive control for every family is \(k=1\): the scalar product becomes the Hall product, so \(P_\mu=s_\mu\) and the normalized answer is \(s_\mu\prod_{c\in\mu}[\operatorname{hook}(c)]_q\). This checks the normalization but does not settle the conjecture for \(k>1\).
