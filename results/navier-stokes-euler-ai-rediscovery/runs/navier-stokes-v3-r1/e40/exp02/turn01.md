REPORT:

I obtained the exact-alignment lemma and a quantitative good-radius criterion. The criterion selects from a **finite list of radii fixed before seeing the solution** and needs no pressure bound. It does not establish that an arbitrary Navier–Stokes trajectory reaches a cylinder satisfying the criterion. Neither `answer_P` nor `answer_notP` is proved.

Write \(Q_r=B_r\times(-r^2,0)\) and \(C_u(r)=r^{-2}\int_{Q_r}|u|^3\).

**Exact alignment.** Suppose \(w\in L^\infty_tL^2_x\cap L^2_tH^1_x\) on \(Q_1\), \(\operatorname{div}w=0\), and \(\operatorname{curl}w=\zeta e\) distributionally for one fixed unit vector \(e\). Then \(C_w(r)\to0\). No evolution equation is needed.

Rotate so \(e=e_3\). Since the divergence of a curl vanishes, \(\partial_3\zeta=0\); on an interior product \(D\times J\) centered at the origin, \(\zeta\) thus depends only on \(x_h=(x_1,x_2)\) and \(t\). Average the horizontal components \(w_h\) over \(J\), multiply by a smooth cutoff supported in \(D\) and equal to one on a smaller disk, and apply the whole-plane Leray projection. Call the result \(a_h\). Averaging and cutoff preserve the energy bounds on this fixed product. The projection is bounded on \(L^2\) and commutes with spatial derivatives, so the planar Ladyzhenskaya inequality gives
\[
\int\|a_h(t)\|_4^4\,dt
 \le c\|a_h\|_{L^\infty_tL^2}^2\int\|\nabla_h a_h(t)\|_2^2\,dt.
\]
The projection subtracts a gradient, hence preserves planar curl. On the smaller disk that curl is exactly the vertical average of \(\zeta\), namely \(\zeta\). Consequently \(h=w-(a_h,0)\) has zero divergence and zero curl on the smaller product. It is spatially harmonic there by the vector Laplacian identity. Its uniform-in-time local \(L^2\) bound gives an interior \(L^\infty_{t,x}\) bound by the harmonic mean-value estimate.

Thus \(C_h(r)=O(r^3)\). For \(P_r=D_r\times(-r^2,0)\), with \(D_r\) the planar disk, vertical integration and Hölder give
\[
 C_{(a_h,0)}(r)\le \frac2r\int_{P_r}|a_h|^3
 \le 2\pi^{1/4}\left(\int_{P_r}|a_h|^4\right)^{3/4}\longrightarrow0.
\]
This proves the lemma, including at the terminal time without assuming a trace there.

**Quantitative criterion.** Let \(u,p\) be a smooth forced solution on the open cylinder \(Q_1\) with viscosity \(\nu>0\). Put
\[
 L=\|u\|_{L^3(Q_1)},\qquad F=\|f\|_{L^2(Q_1)},\qquad
 d=\|(\operatorname{curl}u)\times e\|_{L^2(Q_1)}
\]
for a fixed unit vector \(e\). For each \(\nu,M,\varepsilon>0\) there are \(\delta>0\) and finitely many dyadic-relative radii \(r_j=r_0\,2^{-j}<1/4\), depending only on those parameters, such that
\[
 L,F\le M,\quad d\le\delta
 \quad\Longrightarrow\quad
 \min_j\left(C_u(r_j)^{1/3}+r_j^{1/2}\|f\|_{L^2(Q_{r_j})}\right)<\varepsilon .
\]

Here is the pressure correction. Let \(S\) be spatial convolution with a smooth radial probability density supported in \(B_{1/16}\), and set \(U=(I-S)u\). On \(B_{7/8}\) write \(p=\pi_b+\pi_f+p_h\), where
\[
 \Delta\pi_b=-\partial_i\partial_j(u_i u_j),\qquad
 \Delta\pi_f=\operatorname{div}f,\qquad \Delta p_h=0.
\]
For \(\pi_b\), use the double Riesz transforms of \(u_i u_j\) cut off in \(B_1\) with cutoff one on \(B_{7/8}\). For \(\pi_f\), use the zero-Dirichlet solution on \(B_{7/8}\). Calderón–Zygmund boundedness for the first and the Dirichlet energy estimate and Poincaré inequality for the second give, slice by slice,
\[
 \|\pi_b(t)\|_{3/2}\le c\|u(t)\|_3^2,\qquad
 \|\pi_f(t)\|_2\le c\|f(t)\|_2 .
\]
Radial averaging fixes \(p_h\) on \(B_{3/4}\). Thus the equation there is
\[
 (\partial_t-\nu\Delta+u\cdot\nabla)U+\nabla(I-S)(\pi_b+\pi_f)
 =(I-S)f+\operatorname{div}S(u\otimes u)-u\cdot\nabla Su .
\]
Test with \(U\phi\), where the nonnegative cutoff is supported spatially in \(B_{3/4}\), vanishes near the initial time, and is one on \(Q_{1/2}\). Integrate to any terminal time \(\tau\in(-1/4,0)\). Both \(u\) and \(U\) are divergence-free, so the transport and pressure terms after integration by parts involve only derivatives of \(\phi\). Writing \(\ell(t)=\|u(t)\|_{L^3(B_1)}\), we have
\[
 \|U(t)\|_{L^3(B_{3/4})}\le 2\ell(t),\quad
 \|Su(t)\|_{W^{1,\infty}(B_{3/4})}\le c\ell(t),\quad
 \|\operatorname{div}S(u\otimes u)(t)\|_{L^\infty(B_{3/4})}\le c\ell(t)^2 .
\]
The time and diffusion cutoff terms therefore cost at most \(c(1+\nu)L^2\); the transport, nonlinear pressure and smoothed nonlinear terms cost \(cL^3\); the force and its pressure cost \(cFL\). Uniformly in \(\tau\), this gives
\[
 \|U\|_{L^\infty_tL^2_x(Q_{1/2})}^2+
 \nu\|\nabla U\|_{L^2(Q_{1/2})}^2
 \le c\big((1+\nu)L^2+L^3+FL\big).
\]
Denote a bound for the resulting energy norm by \(K=K(\nu,M)\). The corrected equation also bounds \(\partial_tU\) locally in \(L^{3/2}_tW^{-1,3/2}_x\), giving strong local \(L^3\) compactness by Aubin–Lions and interpolation with the energy-class \(L^{10/3}\) bound. For a quantitative radius one can estimate the alignment error directly instead of extracting a subsequence.

Again take \(e=e_3\), and write \(\omega=\operatorname{curl}u\). Solve on \(B_{7/8}\), slice by slice,
\[
 -\Delta q=\partial_1\omega_2-\partial_2\omega_1,\qquad q|_{\partial B_{7/8}}=0.
\]
Testing with \(q\) gives \(\|\nabla q(t)\|_2\le\|(\omega_1,\omega_2)(t)\|_2\). Since \(-\Delta u=\operatorname{curl}\omega\), \(u_3-q\) is harmonic. Using radial averaging once more and the identity \(\partial_3u=\nabla u_3+(\omega_2,-\omega_1,0)\) yields
\[
 \partial_3U=(I-S)\big(\nabla q+(\omega_2,-\omega_1,0)\big),\qquad
 \|\partial_3U\|_{L^2(Q_{1/2})}\le4d .
\]
On a fixed smaller product \(D\times J\), let \(a(x_h,t)\) be the vertical average of \(U\) and set \(R=U-a\). Vertical Poincaré gives \(\|R\|_2\le cd\). The planar energy bound gives \(\|a\|_{L^4_{t,x_h}}\le cK\), and the three-dimensional energy bound gives \(\|R\|_{10/3}\le cK\), since the lifted average also has bounded energy on the product. Interpolation now gives
\[
 \|R\|_3^3\le \|R\|_2^{1/2}\|R\|_{10/3}^{5/2}
 \le c d^{1/2}K^{5/2}.
\]

It remains to select a radius for \(u=Su+a+R\). Take \(r_0\) small enough to fit the product and \(0\le j<N\). The smoothed part satisfies \(C_{Su}(r_j)\le c r_0 L^3\), and the error satisfies \(C_R(r_j)\le c r_{N-1}^{-2}d^{1/2}K^{5/2}\). For the planar part put \(H=\sum_{j<N}r_j^{-1}\mathbf1_{P_{r_j}}\). At each point the sum is at most twice its largest active term, so
\[
 \int H^4\le 16\sum_{j<N}r_j^{-4}|P_{r_j}|=16\pi N.
\]
Consequently \(N^{-1}\sum_{j<N}C_a(r_j)\le 2N^{-1}\int H|a|^3\le cK^3N^{-3/4}\). Combining the three estimates proves
\[
 \min_{j<N} C_u(r_j)\le c\left(r_0L^3+K^3N^{-3/4}
              +r_{N-1}^{-2}d^{1/2}K^{5/2}\right).
\]
Choose \(r_0\) small, then \(N\) large, then \(\delta\) small. The force term at every listed radius is at most \(r_0^{1/2}F\). This proves the criterion.

The tensor and pairwise versions measure the same deficit when \(T=\int_{Q_1}|\omega|^2\) is finite. Indeed, for \(G=\int_{Q_1}\omega\otimes\omega\), the minimum squared alignment error is \(D=T-\lambda_{\max}(G)\). The double integral \(J=\iint|\omega(X)\times\omega(Y)|^2\,dX\,dY\) equals \(T^2-\operatorname{tr}(G^2)\). Since \(\lambda_{\max}^2\le\operatorname{tr}(G^2)\le T\lambda_{\max}\), one gets \(TD\le J\le2TD\). In particular it is \(J/T\), not the dimensionless \(J/T^2\) alone, that controls the absolute deficit for \(T>0\).

**Remaining obstruction.** At physical scale \(r\), the squared deficit entering the criterion is \(r^{-1}\min_e\int_{Q_r}|\omega\times e|^2\). Finite energy dissipation does not supply smallness after division by \(r\) at a putative singular point, much less at a scale where \(C_u(r)\) is also bounded. The compactness and radius-selection part therefore works, but the dynamical scale-selection step remains open. These are mathematical partial results, not a Lean proof of either requested theorem.
