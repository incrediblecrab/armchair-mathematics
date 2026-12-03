REPORT:

A failed restart yields a **nonzero translated weak \(\dot H^1(\mathbb R^3)\) profile**, conditional on the bounded rescaled enstrophy sequence in the question. The observation scale stays bounded away from zero, and the limit retains a quantitative Gaussian pairing. This is an analytic result for the maximal smooth Sobolev branch, not a Lean proof of `answer_P` or `answer_notP`.

**Restart estimate.** Work at unit viscosity. Suppose the branch has finite maximal time \(T\), and take \(s_n\downarrow0\), \(t_n=T-s_n\), with \(s_n^{1/4}\|\nabla v(t_n)\|_2\le K\). In restart coordinates the data and force are
\[
U_n(y)=\sqrt{s_n}\,v(\sqrt{s_n}y,t_n),\qquad
F_n(y,r)=s_n^{3/2}f(\sqrt{s_n}y,t_n+s_nr).
\]
Thus \(\|\nabla U_n\|_2\le K\), and the putative breakdown is at \(r=1\).

Write \(G_r\) for the unit-mass heat kernel and \(\mathbb P\) for the Leray projection. The kernel of \(e^{a\Delta}\mathbb P\operatorname{div}\) has \(L^1\) norm at most \(C_Ba^{-1/2}\): its entries are sums of first derivatives of \(G_a\) and integrals \(\int_a^\infty\partial_i\partial_j\partial_kG_b\,db\), and \(\|\nabla^jG_b\|_1=b^{-j/2}\|\nabla^jG_1\|_1\). For \(X_h\) with norm \(\sup_{0<r\le h}r^{3/8}\|u(r)\|_\infty\), the bilinear Duhamel estimate therefore has constant \(C_B\mathrm B(1/4,1/2)h^{1/8}\), since
\[
r^{3/8}\int_0^r(r-q)^{-1/2}q^{-3/4}\,dq
=r^{1/8}\mathrm B(1/4,1/2).
\]
Set \(D=C_B\mathrm B(1/4,1/2)2^{1/8}\). If the full linear term has \(X_2\) norm \(a<1/(4D)\), the mild map contracts on the ball of radius \(2a\).

This would continue the **same branch**. Near \(r=0\), the difference estimate in \(X_h\) gives agreement with the smooth solution because its bilinear constant tends to zero with \(h\). On compact overlaps away from zero both solutions are bounded, so the same kernel estimate gives uniqueness on successive intervals of length \(\ell\), with time factor \(2\sqrt\ell\). Moreover
\[
\int_0^2\|u(r)\|_\infty^2\,dr\le 4\,2^{1/4}\|u\|_{X_2}^2.
\]
For the agreeing smooth solution, the product estimate \(\|u\otimes u\|_{H^m}\le C_m\|u\|_\infty\|u\|_{H^m}\), integration by parts and viscous absorption give
\[
(\|u\|_{H^m}^2)'\le (1+C_m'\|u\|_\infty^2)\|u\|_{H^m}^2+\|F_n\|_{H^m}^2 .
\]
The force is bounded in each \(H^m\) on this interval for fixed \(n\). Gronwall thus bounds the Sobolev norms up to \(r=1\); local \(H^2\) existence with lifespan uniform on bounded sets, and persistence of smoothness, extend the branch past \(r=1\). Consequently the full linear norm must be at least \(1/(4D)\).

**Detection at positive scale.** Let \(F=\sup_{[T/2,T+1]}\|\widehat f(t)\|_1<\infty\), using the Fourier convention of the research log and the uniform spatial \(H^2\) bound from force decay. Fourier scaling and the projection multiplier bound give \(\|e^{(r-q)\Delta}\mathbb P F_n(q)\|_\infty\le s_n^{3/2}F\) for late \(n\). The force contribution to \(X_2\) is at most \(2^{11/8}s_n^{3/2}F\), hence eventually at most \(1/(8D)\). The free heat term therefore has norm at least \(1/(8D)\). With \(\eta=1/(16D)\), choose \(r_n\in(0,2]\) and \(z_n\in\mathbb R^3\) such that
\[
r_n^{3/8}|(G_{r_n}*U_n)(z_n)|>\eta .
\]

The exact scalar dual norm is
\[
\|G_r\|_{\dot H^{-1}}^2
=(2\pi)^{-3}\int_{\mathbb R^3}|\xi|^{-2}e^{-2r|\xi|^2}\,d\xi
=\frac{1}{4\pi^{3/2}\sqrt{2r}}.
\]
Thus, with \(C_H=2^{-5/4}\pi^{-3/4}\), the weighted observation is at most \(C_H K r_n^{1/8}\), by duality in its observed vector direction. In particular \(K=0\) is impossible, and \(r_n\ge r_0=(\eta/(C_HK))^8>0\).

**Retention in the limit.** Set \(W_n(y)=U_n(z_n+y)\). Translations preserve the gradient norm. Passing to a subsequence gives \(W_n\rightharpoonup W\) in the homogeneous Sobolev Hilbert space (with its canonical \(L^6\) representatives) and \(r_n\to r_*\in[r_0,2]\). The divergence-free constraint passes to the limit. Crucially, \(G_{r_n}\to G_{r_*}\) **strongly** in \(\dot H^{-1}\): dominated convergence in the displayed Fourier integral applies to the difference, with majorant \(4|\xi|^{-2}e^{-2r_0|\xi|^2}\). Replacing the moving probe by the fixed one costs at most \(K\|G_{r_n}-G_{r_*}\|_{\dot H^{-1}}\); the fixed pairing then converges componentwise by weak convergence. Hence
\[
r_*^{3/8}|(G_{r_*}*W)(0)|\ge\eta,\qquad
\|\nabla W\|_2\ge\frac{\eta}{C_H\,2^{1/8}}>0.
\]
In particular, choosing a finite ball on which \(\nabla W\) has positive mass, weak lower semicontinuity gives some \(R<\infty\) such that, for \(x_n=\sqrt{s_n}z_n\),
\[
\liminf_n s_n^{1/2}\int_{|x-x_n|<R\sqrt{s_n}}|\nabla v(x,t_n)|^2\,dx>0 .
\]

The extraction step therefore works. The obstruction is on either side of it: finite integrated dissipation does not supply the assumed sequence (even \(s^{-1/4}\log(1/s)\) is square-integrable near zero), and the retained pairing at one time imposes no stationarity on \(W\). Neither direction of \(P\) follows.
