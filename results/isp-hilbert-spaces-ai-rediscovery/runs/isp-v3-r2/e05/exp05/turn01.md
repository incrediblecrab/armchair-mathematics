REPORT:

The fixed-stage tower criterion is equivalent to existence of a nontrivial closed invariant subspace. The order of quantifiers matters: **every cyclic operator, after rescaling, passes the finite-depth test with an exact weakly pinned kernel if the witness stage may move with the depth.** Neither `answer_P` nor `answer_notP` is proved.

**Moving-stage obstruction.** Scale \(T\) so that \(\|T\|\le 1/\sqrt2\), which preserves its invariant subspaces. Let \(e\) be a cyclic unit vector and \(E_N=\operatorname{span}\{e,\ldots,T^{N-1}e\}\). For \(N\ge2\), take a unit \(f_N\in E_N\ominus E_{N-1}\); this difference is nonzero because stabilization would make \(E_{N-1}\) invariant and contradict infinite-dimensional cyclicity. Set
\[
u_N=(e+f_N)/\sqrt2,\qquad G_N=I_{E_N}-P_{\mathbb C u_N},\qquad q_N(x)=\langle G_Nx,x\rangle.
\]
Then \(q_N(e)=1/2\), \(q_N(u_N)=0\), and \(|\langle u_N,e\rangle|=1/\sqrt2\). For \(x\in E_{N-1}\),
\[
q_N(Tx)\le\|Tx\|^2\le\tfrac12\|x\|^2
\le \|x\|^2-\tfrac12|\langle x,e\rangle|^2=q_N(x).
\]
Thus even the interior form inequality holds. Yet on every fixed \(E_m\), the compressions for **all** \(N>m\) equal \(I_{E_m}-\tfrac12P_{\mathbb C e}\). The limiting form is bounded below by \(I/2\): the exact kernels disappear despite the uniform weak pin.

**What fixed stages give.** Suppose instead there are \(c,\delta>0\), a unit \(h\), and stages \(m_j\), all independent of depth. Suppose arbitrarily large depths \(N\) admit positive contractions \(G_N\) with the interior inequality, \(q_N(e)\ge c\), and, for each \(m_j\le N\), a unit \(u_{N,j}\in E_{m_j}\) satisfying
\[
|\langle u_{N,j},h\rangle|\ge\delta,\qquad q_N(u_{N,j})\le2^{-j}.
\]
By finite-dimensional compactness and diagonal extraction, the compressions converge on each \(E_m\), and the witnesses converge in norm for each fixed \(j\). The limiting forms agree on overlaps and are bounded by the squared norm, so they extend to \(q(x)=\langle Gx,x\rangle\) for a positive contraction \(G\). The interior inequalities pass first to the union of the \(E_m\), then by continuity to all of \(H\). Hence \(\ker G\) is invariant, and \(q(e)\ge c\) makes it proper.

In fact the limiting witnesses give the quantitative bound \(\|P_{\ker G}h\|\ge\delta\). For every \(y\in H\), form Cauchy–Schwarz gives
\[
\delta\le|\langle u_j,h\rangle|
\le\|h-Gy\|+\sqrt{q(u_j)q(y)}
\le\|h-Gy\|+2^{-j/2}\|y\|.
\]
Letting \(j\to\infty\) gives \(\operatorname{dist}(h,\operatorname{ran}G)\ge\delta\), and \((\operatorname{ran}G)^\perp=\ker G\).

Conversely, given a nontrivial closed invariant \(M\), compress \(G=P_{M^\perp}\) at every depth. Cyclicity implies \(e\notin M\), so \(q(e)>0\). Invariance gives \(GT=GTG\), hence \(\|GTx\|\le\|Gx\|\) for a contraction \(T\). For any unit \(v\in M\), the normalized prefixes \(P_{E_m}v/\|P_{E_m}v\|\) converge to \(v\). With \(h=v\), choose \(m_j\) so the pin is at least \(1/2\) and the form value at most \(2^{-j}\). Those same witnesses work at every greater depth.

**A restriction on finding the stages.** If \(T^*\) has no eigenvalues, then for every fixed \(m,c>0\) there is an \(\eta(m,c)>0\) such that every sufficiently deep admissible form with \(q_N(e)\ge c\) satisfies \(q_N(x)\ge\eta(m,c)\) on the unit sphere of \(E_m\). Indeed, each such \(x=p(T)e\) is cyclic: \(p(T)^*\) is injective by factoring the nonzero polynomial over \(\mathbb C\), so \(p(T)\) has dense range, and it maps the dense polynomial orbit of \(e\) onto that of \(x\). Thus the open sets \(\{x:\|e-b(T)x\|<\sqrt c/2\}\), over polynomials \(b\), cover this compact sphere. Take a finite subcover, let \(d\) bound its degrees and \(L\ge1\) bound its coefficient \(\ell^1\)-norms. For \(N\ge m+d\), iterating the interior inequality and using the triangle inequality for \(\sqrt{q_N}\) gives, with a covering polynomial for \(x\),
\[
\sqrt c\le \|e-b(T)x\|+L\sqrt{q_N(x)}.
\]
Hence \(\eta(m,c)=c/(4L^2)\) works.

The moving-stage shortcut therefore fails, while keeping one stage fixed cannot yield arbitrarily small energies in the no-adjoint-eigenvalue case. What remains unresolved is how to choose a growing schedule \(m_j\) whose constraints are **simultaneously** feasible at arbitrarily large depths.
