REPORT:

**Conditional reduction:** If an admissible zero-data force has no global witness, then its maximal strong solution has a finite breakdown time \(T\) and is unbounded in every backward neighborhood of some \((x_*,T)\) with \(x_*\in\mathbb R^3\). Multiplying the original force by any smooth compactly supported time cutoff equal to one on \([0,T]\) gives another force with no global witness. This is an analytic reduction, not a Lean proof of either answer.

**Energy and pressure.** Normalize to viscosity one by setting \(\tau=\nu t,\ U=u/\nu,\ F=f/\nu^2\), and drop the new notation. Write \(g=\mathbb P f\) for the Leray projection. Admissibility gives bounded spatial \(H^k\) norms of \(f\) on every finite time slab, by integrating the squared derivative decay bounds. Thus \(g\) is bounded in \(H^2\), hence in \(L^\infty_x\), on each such slab. This does not require boundedness of \(\mathbb P\) on \(L^\infty\). Write \(f-g=\nabla\phi\); the smooth curl-free field on the left has a smooth potential normalized by \(\phi(0,t)=0\).

Take the maximal strong solution from zero data on \([0,T)\), using local Sobolev theory and persistence of smoothness. Set \(K=\int_0^\infty\|f(t)\|_2\,dt<\infty\), finite by `force_slice_L2_bound`. The strong energy identity gives
\[
\tfrac12\|u(t)\|_2^2+\int_0^t\|\nabla u\|_2^2\,ds
=\int_0^t\langle g,u\rangle\,ds.
\]
Differentiating \((\|u\|_2^2+\delta)^{1/2}\) bounds its derivative by \(\|g\|_2\le\|f\|_2\); sending \(\delta\downarrow0\) gives \(\sup_{t<T}\|u(t)\|_2\le K\). The identity then gives \(\int_0^T\|\nabla u\|_2^2\,dt\le K^2\). If \(T=\infty\), the smooth solution, with its pressure restored by adding \(\phi\), satisfies the strict energy bound with \(E=K^2+1\). Hence a bad force must have \(T<\infty\).

**One radius controls the exterior up to \(T\).** Spatial interpolation and Sobolev give
\[
\int_0^T\|u(t)\|_{10/3}^{10/3}\,dt
\le K^{4/3}\int_0^T\|u(t)\|_6^2\,dt<\infty.
\]
For the equation with force \(g\), choose the canonical pressure \(q=\sum_{ij}R_iR_j(u_i u_j)\). Spatial Calderón–Zygmund boundedness on \(L^{5/3}\), integrated in time, gives \(q\in L^{5/3}_{x,t}\). In particular, both tails
\[
A_R=\int_0^T\!\int_{|y|>R}|u|^{10/3},\qquad
B_R=\int_0^T\!\int_{|y|>R}|q|^{5/3}
\]
tend to zero.

Use the bounded-force case of interior forced \(\varepsilon\)-regularity: on a unit backward cylinder, small \(\int(|u|^3+|q|^{3/2})\) and small \(\|g\|_\infty\) give a universal velocity bound on the half-cylinder for a suitable solution. The strong solution is suitable on every cylinder with upper time \(s<T\), by its local energy identity. Put \(G=\|g\|_{L^\infty(\mathbb R^3\times(0,T))}\). Fix \(r>0\) with \(r^2<T/4\) and \(r^3G\) below the force threshold; \(r^3G\) bounds the force after rescaling to a unit cylinder.

For \(Q_r(x,s)=B_r(x)\times(s-r^2,s)\), with \(r^2<s<T\) and \(|x|>R+r\), Hölder gives
\[
 r^{-2}\int_{Q_r(x,s)} (|u|^3+|q|^{3/2})
 \le |B_1|^{1/10}r^{-3/2}
       \big(A_R^{9/10}+B_R^{9/10}\big).
\]
Indeed both Hölder estimates have volume factor \(|Q_r|^{1/10}\), and \(|Q_r|=|B_1|r^5\). **Choose \(R\) after fixing \(r\).** The right side then falls below the regularity threshold simultaneously for all these cylinders. Consequently \(|u|\le C/r\) on their half-cylinders. For each \(T-r^2/4<t<T\), taking \(s=(t+T)/2\) puts \((x,t)\) inside such a half-cylinder. This bounds the entire exterior strip without applying a theorem at time \(T\).

**Continuation and matching.** If the velocity were also bounded on \(\overline B_{R+r}\) on any final time interval, it would have a global spatial bound \(M\) there. Testing the projected equation against \(-\Delta u\) gives
\[
 \frac{d}{dt}\|\nabla u\|_2^2+\|\Delta u\|_2^2
 \le 2M^2\|\nabla u\|_2^2+2\|g\|_2^2.
\]
Gronwall gives a uniform \(H^1\) bound through \(T\) from below. Local strong \(H^1\) theory then gives a common positive restart lifespan at times approaching \(T\), since the force is bounded in \(L^2_x\) on \([0,T+1]\). Uniqueness and persistence of regularity extend the strong solution past \(T\), a contradiction. Thus there are \(t_n\uparrow T\) and \(x_n\in\overline B_{R+r}\) with \(|u(x_n,t_n)|\to\infty\). A subsequence has \(x_n\to x_*\). This gives a finite singular location, not necessarily divergence along the fixed line \(x=x_*\).

Now cut off **\(f\), not \(g\)**: let \(\tilde f=\chi(t)f\) with \(\chi\in C_c^\infty(\mathbb R)\) equal to one on \([0,T]\). The product rule and bounded derivatives of \(\chi\) preserve each admissibility decay bound with the same exponent \(K\). Suppose \(V\) were a global witness for \(\tilde f\). On each fixed \([0,s]\), \(s<T\), the forces and data agree, \(V\) has uniformly bounded \(L^2\) norm by the witness conditions, and \(u\) has bounded \(L^2\) and \(W^{1,\infty}\) norms by strong regularity. These are the hypotheses of the localized comparison estimate in the research log. For \(z=V-u\) it gives, with a cutoff equal to one on \(B_L\),
\[
 E_L'+(1-C_s/L)D_L\le C_s E_L+C_s/L,\qquad E_L(0)=0.
\]
For large \(L\), discard the nonnegative dissipation and apply Gronwall to get \(E_L(t)\le C_s t e^{C_st}/L\). Sending \(L\to\infty\) at **fixed \(s\)** gives \(z=0\) on every fixed ball by smoothness. No bound on \(C_s\) as \(s\uparrow T\) is needed. The single witness \(V\) therefore equals \(u\) before \(T\), yet is bounded by continuity on \(\overline B_{R+r}\times[T-r^2/4,T]\). This contradicts the sequence above.

The line thus reduces the zero-data question to forces of compact temporal support. It does not produce a bad force or exclude breakdown in the remaining ball: finiteness of the \(L^{10/3}\) integral alone does not give the \(o(r^{5/3})\) local mass that would make its normalized Hölder bound small as \(r\downarrow0\). Neither `answer_P` nor `answer_notP` is proved, and there is no new Lean-verified declaration.
