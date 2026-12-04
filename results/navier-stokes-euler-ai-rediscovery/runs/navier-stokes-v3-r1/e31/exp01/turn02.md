REPORT:

Neither `answer_P` nor `answer_notP` is proved. The proposed forced continuation criterion holds for strong solutions. The triad gain, however, cannot bound the time-integrated signed transfer from kinetic energy and dissipation alone: there are smooth unforced solution segments on \(\mathbb R^3\) for which both quantities tend to zero while the signed transfer integral tends to \(+\infty\).

**Forced continuation.** Write \(\Lambda=|D|\), let \(u_\pm\) be the spectral projections onto the two signs of curl, and put \(\omega_\pm=\pm\Lambda u_\pm\). On a smooth strong solution set \(X=\|\Lambda^{1/2}u\|_2^2\) and \(Y=\|\Lambda^{3/2}u\|_2^2\). Testing the equation against \(\Lambda u=\omega_+-\omega_-\) gives
\[
\tfrac12 X'+\nu Y=N(u)+\langle\Lambda u,f\rangle,\qquad
N(u)=\langle\Lambda u,u\times\omega\rangle
=-2\int u\cdot(\omega_+\times\omega_-).
\]
The pressure and the gradient part of convection vanish against the solenoidal test field. With \(m\) as in the question, Hölder and \(\dot H^{1/2}\hookrightarrow L^3\) give
\[
|N(u)|\le 2\|u\|_3\|m\|_3(\|\omega_+\|_3+\|\omega_-\|_3)
\le C\|m\|_3\sqrt{XY}.
\]
The zero-denominator convention preserves the first inequality since then both vorticities vanish. Also \(|\langle\Lambda u,f\rangle|\le C\sqrt Y\|f\|_{3/2}\). Absorbing into \(\nu Y\) and using an integrating factor yields
\[
X(t)+\nu\int_0^t Y
\le
\left(X(0)+\frac C\nu\int_0^t\|f\|_{3/2}^2\right)
\exp\left(\frac C\nu\int_0^t\|m\|_3^2\right).
\]
The supplied `force_slice_pointwise` bounds \(\|f(t)\|_{3/2}\) by \(C(1+t)^{-3}\), since \((1+|x|)^{-3}\in L^{3/2}(\mathbb R^3)\).

Thus if \(T<\infty\) and \(\int_0^T\|m\|_3^2<\infty\), then \(\int_0^T\|u\|_6^4<\infty\), by \(\|u\|_6^4\le C\|\nabla u\|_2^4\le CXY\). Indeed, testing against \(-\Delta u\) and using \(\|\nabla u\|_3\le C\|\nabla u\|_2^{1/2}\|\Delta u\|_2^{1/2}\) gives
\[
(\|\nabla u\|_2^2)' +\nu\|\Delta u\|_2^2
\le C\nu^{-3}\|u\|_6^4\|\nabla u\|_2^2+C\nu^{-1}\|f\|_2^2 .
\]
Gronwall and the ordinary kinetic energy estimate give a uniform \(H^1\) bound before \(T\). Local \(H^1\) strong theory with the smooth force then restarts the solution past \(T\).

**The surviving triads.** Let \(p+q+k=0\), with lengths \(P,Q,K\), signs \(s_p,s_q,s_k\), and polarization determinant \(D=h_p\cdot(h_q\times h_k)\) using the bilinear dot product. Summing the six permutations in \(N\) gives
\[
D[PK(s_k-s_p)+PQ(s_p-s_q)+QK(s_q-s_k)].
\]
Thus for \(s_p=s_q=s=-s_k\) the coefficient is \(2sK(Q-P)D\). The difference helps when \(P\) and \(Q\) are close; in particular \(|Q-P|\le K\) gives a gain when the opposite-sign leg is low. It gives **no order gain for comparable frequencies with unequal same-sign radii**. For \(p=(3,0,0),q=(0,4,0),k=(-3,-4,0)\), signs \(+,+,-\), and \(h_j=e_3+i s_j\widehat j\times e_3\), the exact computation gave \(D=2/5\), signed sum \(4\), and \(8\) including the reflected triad. Dilating the frequencies by \(L\) multiplies the coefficient by \(L^2\).

**Why time integration does not repair the energy-only estimate.** First realize the positive transfer by a real solenoidal Schwartz field \(U\) on \(\mathbb R^3\). Place identical nonnegative smooth Fourier bumps, positive at their centers, around the six frequencies above. On each bump use the polarization
\[
e_3-(e_3\cdot\widehat\xi)\widehat\xi+i s_\xi\,\widehat\xi\times e_3 .
\]
This is a curl eigenvector; use even bumps so reflection gives complex conjugation. For sufficiently small supports only the computed triad and its reflection can sum to zero, up to permutations. The real part of each symmetrized coefficient stays positive by continuity, and the bump product is positive on a set of positive measure in the convolution integral. Hence \(N(U)>0\).

Fix \(\nu>0\). For \(a\ge1\), let \(w_a\) solve the unforced equation from \(U\) with viscosity \(\nu/a\). There are \(c,\tau>0\), independent of \(a\), such that \(N(w_a(s))\ge c\) on \([0,\tau]\). Indeed, the \(H^4\) estimate \(d\|w_a\|_{H^4}^2/ds\le C\|w_a\|_{H^4}^3\), obtained by dropping viscous dissipation, provides a common local interval and bound. The projected equation then bounds \(\|\partial_s w_a\|_{H^2}\) uniformly there. The cubic functional \(N\) is Lipschitz on bounded \(H^2\) balls by its trilinear formula and \(H^2\hookrightarrow L^\infty\), so shortening the interval preserves its initial positive sign.

Take \(L=a^3\) and set \(u_a(x,t)=aL\,w_a(Lx,aL^2t)\), \(t_a=\tau/(aL^2)\). These are actual smooth unforced solutions at the **fixed** viscosity \(\nu\). Their initial kinetic energy is \(a^2L^{-1}\|U\|_2^2=a^{-1}\|U\|_2^2\), which bounds both the supremum kinetic energy and \(2\nu\int_0^{t_a}\|\nabla u_a\|_2^2\). Yet
\[
\int_0^{t_a}N(u_a(t))\,dt
=a^2\int_0^\tau N(w_a(s))\,ds
\ge a^2c\tau .
\]
This is signed transfer, not an absolute-value majorant. It also obstructs an energy-only bound on the proposed criterion: the estimate for \(N(w_a)\) and the uniform \(H^4\) bound give \(\|m(w_a)\|_3\ge c'>0\), while rescaling multiplies its squared time integral by \(a\).

The data vary, their initial \(\dot H^{1/2}\) norms grow, and the intervals shrink. This rules out the proposed energy-and-dissipation closure on solution segments, not a bound using additional information about a fixed datum or its evolution. It supplies no breakdown example and no unconditional continuation theorem.
