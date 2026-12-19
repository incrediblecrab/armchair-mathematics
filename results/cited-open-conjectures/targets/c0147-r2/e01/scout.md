I don’t have an exact counterexample. The strongest refinement I can justify from classical results is that the first search has a sharper boundary: **at \(k=2\), the coefficient vanishes whenever \(\lambda_1+\lambda_2<N\)**, not just when \(2\lambda_1<N\).

1. **Boundary search — Littlewood–Richardson dominance.** If \(c_{uv}^{a}c_{uv}^{\lambda}\ne0\), the classical LR dominance bounds give \(a\unlhd u+v\) and \(u\cup v\unlhd\lambda\), where \(u\cup v\) is the sorted union of the parts. Since \(a\unrhd\mu\), this gives
   \[
   N\le a_1\le u_1+v_1\le\lambda_1+\lambda_2.
   \]
   Thus in the \(2\lambda_1-N=1\) strip only \(\lambda_2=\lambda_1-1,\lambda_1\) survive; in the other strip one needs \(\lambda_2\ge\lambda_1-3\). This prunes the **output** coefficients, not the principal system being inverted. For a nonzero exact control, Macdonald’s one-row generating function and the ordinary Cauchy identity give
   \[
   [s_\lambda]\frac{J_{(n)}(X;q,q^k)}{(1-q)^n}
   =[n]_q!\,s_\lambda(1,q,\ldots,q^{k-1}).
   \]
   This tests the LR calculation and the integral-form normalization together.

2. **Large-\(k\) bands — character conversion and Newton differences.** For an independent check on the signed layer data, the classical Frobenius character formula gives
   \[
   [s_\lambda]s_\rho[X(1-t)]
   =\sum_{\nu\vdash n}\frac{\chi^\rho(\nu)\chi^\lambda(\nu)}{z_\nu}
     \prod_i(1-t^{\nu_i}).
   \]
   Murnaghan–Nakayama supplies the characters without enumerating fillings a second time. Once the layers are known, root isolation is optional. For each fixed band start, the proposed binomial sum is a polynomial \(P(k)\) of degree at most \(n-1\) on \(k>U\). Thus **\(k=8,\ldots,15\)** determine it for \((3,3,2)\), and **\(k=11,\ldots,19\)** for \((4,3,2)\). If all forward differences at some \(K\) are nonnegative, Newton’s formula \(P(K+m)=\sum_i\Delta^iP(K)\binom mi\) certifies the entire integer tail. For a polynomial with positive leading coefficient such a \(K\) always exists; the preceding integers can be checked directly.

3. **Moment search — Jack limit and exact centering.** The classical Jack limit gives an independent check on \(m_0\): the normalized function at \(q=1\) is \(k^{|\mu|}J_\mu^{(1/k)}\) in the integral Jack normalization. More strongly, (2.1) shows that inverting \(q,t\) multiplies the degree-\(n\) inner product by the common scalar \((t/q)^n\), so the monic \(P_\mu\) is unchanged. Hence every normalized Schur coefficient satisfies \(F(q)=q^D F(q^{-1})\), where \(D=\sum_{c\in\mu}(\operatorname{arm}(c)+k(\operatorname{leg}(c)+1)-1)\). The exact centers \(D/2\) for the two proposed shapes are **\(17k-2\)** and **\(16k\)**, respectively. All odd centered moments vanish. Writing \(M_i\) for the centered moments, the full proposed PSD test therefore reduces to
   \[
   M_0,M_2,M_4\ge0,\qquad M_0M_4-M_2^2\ge0.
   \]
   The same reciprocity means that degree \(64\) already covers the first search up to reflection for \(N=9,13\); for \(N=17\), the center is \(88\).

These are exact controls and search reductions. None supplies a negative coefficient or a negative moment minor, so they do not decide the conjecture.
