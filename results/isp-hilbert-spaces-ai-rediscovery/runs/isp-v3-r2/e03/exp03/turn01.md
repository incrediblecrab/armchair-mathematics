REPORT:

Neither `answer_P` nor `answer_notP` is proved. The half-plane argument does give a conditional result: **one rational cut supplies both a norm-convergent unit range witness and a complementary pin along the entire bounded-conditioning subsequence**, without further extraction. This is a mathematical proof, not a compiled Lean theorem.

Relabel the subsequence by \(n\), and rescale the similarities so that \(\|S_n\|=1\) and \(\|S_n^{-1}\|\le K\). All diagonal entries of \(D_n\) lie in the closed disk \(\Delta=\{|z|\le\|T\|\}\), since they are eigenvalues of \(T_n\).

Fix a free ultrafilter and form the Hilbert ultraproduct of the \(E_n\). Write \(A=[T_n]\), \(D=[D_n]\), \(S=[S_n]\), and \(Jx=[P_nx]\). Then \(J\) is isometric, \(S\) is invertible, and \(A=SDS^{-1}\). Since \(P_n\to I\) strongly,
\[
AJ=JT,\qquad A^*J=JT^*.
\]
Indeed, the error in the first identity is represented by \(P_nT(P_n-I)x\), and the adjoint calculation is identical. Thus \(JJ^*\) commutes with \(A\). The idempotent \(S^{-1}JJ^*S\) commutes with the normal operator \(D\), hence with \(D^*\) by Fuglede. Its closed range \(\mathcal K=S^{-1}JH\) therefore reduces \(D\). Put \(N=D|_{\mathcal K}\) and \(R=J^{-1}S|_{\mathcal K}\). Then \(N\) is normal and \(T=RNR^{-1}\).

The key to avoiding further extraction is to **fix this one normal model**. For any free ultrafilter \(\mathcal V\) on the same subsequence, \(W=S_{\mathcal V}^{-1}J_{\mathcal V}R\) satisfies \(D_{\mathcal V}W=WN\). Fuglede–Putnam gives \(D_{\mathcal V}^*W=WN^*\). Consequently
\[
[f(D_n)]_{\mathcal V}W=Wf(N)
\]
first for polynomials in \(z,\bar z\), then by uniform approximation for every \(f\in C(\Delta)\). Writing \(F_n(f)=S_nf(D_n)S_n^{-1}P_n\), this says
\[
[F_n(f)x]_{\mathcal V}=J_{\mathcal V}Rf(N)R^{-1}x.
\]
Since this holds for every free ultrafilter and \(P_n\to I\) strongly, \(F_n(f)x\to Rf(N)R^{-1}x\) in ordinary norm. Otherwise an infinite subsequence on which the error stays bounded below would support a contradicting ultrafilter.

Now \(h=R^{-1}e\) is cyclic for \(N\). Its spectrum has two distinct points: a normal operator with singleton spectrum is scalar and cannot have a cyclic vector in infinite dimension. Separate the points by a rational threshold \(a\) for \(u=\operatorname{Re}\) or \(u=\operatorname{Im}\). Choose continuous \(f,g\) supported strictly on opposite sides, respectively \(u<a\) and \(u>a\), each nonzero at its chosen spectral point. Then \(f(N)h\ne0\): otherwise \(f(N)\) annihilates the dense polynomial orbit of \(h\), contradicting \(f(N)\ne0\). Likewise \(g(N)h\ne0\).

Let \(M_n\) be the \(S_n\)-image of the coordinate span for \(u(\lambda)<a\). It is \(T_n\)-invariant, and \(F_n(f)e\in M_n\) converges to \(Rf(N)h\ne0\), so normalization gives the unit range witness. Meanwhile \(F_n(g)\) annihilates \(M_n\) and has norm at most \(K\|g\|_\infty\). Applying it to \(e-m\) for every \(m\in M_n\) gives the pin
\[
\liminf_n\operatorname{dist}(e,M_n)
\;\ge\; \frac{\|Rg(N)h\|}{K\|g\|_\infty}>0.
\]
The invariant subspace in \(H\) can even be identified directly: \(R\ker g(N)\) is closed and \(T\)-invariant, contains \(Rf(N)h\ne0\) because \(gf=0\), and excludes \(e\).

This rules out bounded conditioning for a counterexample. It does not force such conditioning: for instance, a nonzero quasinilpotent operator cannot have this profile, because its normal model would have norm equal to its spectral radius, zero. The argument gives no witness when the sections are defective or every diagonalizable subsequence loses the conditioning bound.
