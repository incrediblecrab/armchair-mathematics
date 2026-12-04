REPORT:

The scale-selection step works informally: for preterminal strong solutions, **one small velocity component suffices to find a pressure-free good radius**, and the direction need not persist across scales. Combined with the pressure-free estimate in the research log, this gives local \(L^5\) in the finite-energy setting of that estimate. It does not prove `answer_P` or `answer_notP`. I obtained no new compiled Lean declaration.

Write \(Q_s=B_s\times(-s^2,0)\) and \(\mathcal C[a](s)=s^{-2}\int_{Q_s}|a|^3\). The precise scale-selection claim is: for each \(\nu>0\), \(M<\infty\), and \(\varepsilon>0\), there is \(\delta>0\) such that
\[
\mathcal C[U](1)\le M,\qquad
\inf_{|e|=1}\mathcal C[U\cdot e](1)+\|g\|_{L^2(Q_1)}<\delta
\]
imply that some \(0<\theta<1/4\) satisfies
\[
\mathcal C[U](\theta)^{1/3}
+\theta^{1/2}\|g\|_{L^2(Q_\theta)}<\varepsilon.
\]
There is no pressure norm or kinetic-energy norm in \(\delta\).

**1. Compactness modulo harmonic gradients.** Suppose scale selection fails, and take a sequence \(U_n,g_n,e_n\) with \(\mathcal C[U_n](1)\le M\), \(\|U_n\cdot e_n\|_3+\|g_n\|_2\to0\), and no good radius. Pass to \(e_n\to e\). Then \(\|U_n\cdot e\|_3\to0\), since the cost of replacing \(e_n\) by \(e\) is at most \(M^{1/3}|e_n-e|\).

Here are the pressure-independent bounds needed for compactness. Suppress \(n\), let \(E_s\) denote the pressure-gradient projection from the steady Dirichlet Stokes problem on \(B_s\), and put \(h_s=E_s U\), \(w_s=U-h_s\). Since \(U\) is divergence-free, \(h_s\) is a harmonic gradient. The corrected equation is
\[
\partial_t w_s-\nu\Delta w_s+\operatorname{div}(U\otimes U)+\nabla\pi_s=g.
\]
Indeed, \(I-E_s\) kills the original pressure gradient and \(\Delta h_s=0\). The ball Stokes estimates give \(\|h_s(t)\|_q\lesssim\|U(t)\|_q\) for \(q=2,3\). The three mean-zero pieces of \(\pi_s\) have spatial norms bounded respectively by
\[
C\nu\|\nabla U(t)\|_2,\qquad C\|U(t)\|_3^2,\qquad C\|g(t)\|_2
\]
in \(L^2,L^{3/2},L^2\). These constants are uniform for \(3/4\le s\le15/16\).

For clarity, the viscous pressure estimate does not require an *a priori uniform* bound on \(\nabla U_n\). Truncate at \(\tau<0\) close to zero and write \(X_\tau(s)=\int_{B_s\times(-s^2,\tau)}|\nabla U|^2\). For \(d=s-\rho>0\), test the corrected equation by cutoff \(w_s\), with spatial support in \(B_{s-d/2}\), equal to \(w_s\) on \(Q_\rho\) and cut off at the bottom of \(Q_s\). In the convection term write \((U\cdot\nabla)U=(U\cdot\nabla)w_s+(U\cdot\nabla)h_s\). The former gives a cutoff flux; the latter costs \(Cd^{-1}\|U\|_{L^3(Q_s)}^3\), by the interior harmonic \(L^3\) gradient estimate. The nonlinear pressure has the same cost. The viscous pressure costs at most
\[
C\nu d^{-1}X_\tau(s)^{1/2}\|w_s\|_{L^2(Q_s)}
\le \eta\nu X_\tau(s)+C_{\nu,\eta}d^{-2}\|U\|_{L^2(Q_s)}^2.
\]
The force and force-pressure terms cost at most \(C(1+d^{-1})\|g\|_2\|w_s\|_2\); the time and Laplacian cutoffs cost \(C_\nu d^{-2}\|w_s\|_2^2\). Recovering \(\nabla U\) on \(Q_\rho\) from \(\nabla w_s\) costs another \(Cd^{-2}\|U\|_2^2\) by harmonicity. Thus, adjusting \(\eta\),
\[
\nu X_\tau(\rho)+
\sup_{-\rho^2<t<\tau}\|w_s(t)\|_{L^2(B_\rho)}^2
\le \eta\nu X_\tau(s)+C_{\nu,M,\eta}d^{-2}.
\]
Iterate from \(7/8\) towards \(15/16\) with halved gaps and \(4\eta<1\). The remainder vanishes because \(X_\tau(15/16)\) is finite for each preterminal solution at each fixed truncation. Only then take \(\tau\uparrow0\). This bounds \(\nabla U_n\) uniformly on \(Q_{7/8}\).

Fix the projection at \(s=7/8\). The same estimate gives \(w_n\) bounded in \(L^\infty_tL^2_x\cap L^2_tH^1_x\) on \(Q_{3/4}\). The corrected equation bounds \(\partial_t w_n\) in \(L^{3/2}_tW^{-1,3/2}_x\) there. Aubin–Lions gives strong \(L^2\) convergence and interpolation with the bounded \(L^{10/3}\) norm gives **strong \(L^3(Q_{3/4})\) convergence**, up to the open terminal time. Write \(w_n\to w\), \(h_n\rightharpoonup h\) in \(L^3\) for the latter convergence, and \(u=w+h\). Then \(u\cdot e=0\), \(\operatorname{div}u=0\), and \(\nabla u\in L^2\).

**2. The limit has a scalar drift-diffusion equation.** Take the spatial curl before passing to the limit. In \(U_n\otimes U_n\), both cross terms pass distributionally by strong–weak convergence. The term without a strongly convergent factor satisfies
\[
\operatorname{div}(h_n\otimes h_n)=\nabla(|h_n|^2/2)
\]
because \(h_n\) is curl-free and divergence-free. Its curl therefore vanishes exactly. The weak limit \(h\) has the same spatial properties, so the resulting equation is the curl equation for \(u\), with zero force.

Rotate \(e\) to \(e_3\). Now \(u_3=0\) and \(\operatorname{div}_h u_h=0\). With \(\zeta=\partial_1u_2-\partial_2u_1\in L^2\), the third curl equation becomes
\[
\partial_t\zeta-\nu\Delta\zeta+\operatorname{div}(u\zeta)=0.
\]
The nonlinear identity here holds distributionally: apply the horizontal divergence-curl identity to spatial mollifications of \(u\), which preserve both constraints, and pass using local \(L^3\) convergence of velocity and \(L^2\) convergence of its gradient.

**3. Gaining enough vorticity integrability.** Directly testing this equation by \(\zeta\) would leave the uncontrolled cutoff flux \(|u|\zeta^2\). Instead, if \(\zeta\in L^p\), \(p\ge2\), choose \(1<q\le2\) with \(3q/2\le p\). I claim that \(\zeta\in L^{5q/3}\) on a smaller terminal cylinder.

To justify the test, mollify \(\zeta\) in space. The transport commutator tends to zero in local spacetime \(L^1\), including on time intervals ending at zero. Indeed, since \(\operatorname{div}u=0\), it can be written, up to sign, as
\[
\int \nabla\rho_\epsilon(y)\cdot[u(x)-u(x-y)]
                       [\zeta(x-y)-\zeta(x)]\,dy .
\]
On an interior cylinder its \(L^1\) norm is bounded by \(C\|\nabla u\|_2\) times the supremum of the \(L^2\) translation differences of \(\zeta\) for \(|y|\le\epsilon\), using a slightly larger spatial domain. This tends to zero.

Take \(\beta(s)=(1+s^2)^{q/2}-1\), and convex truncations \(\beta_K\) obtained by smoothly cutting off \(\beta''\) outside \([-K,K]\), leaving \(\beta_K(0)=\beta_K'(0)=0\) and \(0\le\beta_K''\le\beta''\). Test the mollified equation with a nonnegative interior cutoff times \(\beta_K'(\zeta_\epsilon)\). For fixed \(K\) the commutator error vanishes because \(\beta_K'\) is bounded. The cutoff terms are bounded independently of \(K,\epsilon\) by a constant times
\[
\int (1+|u|)(1+|\zeta_\epsilon|^q),
\]
uniformly finite precisely because \(u\in L^3\) and \(3q/2\le p\). The cutoff vanishes at the bottom, so no vorticity trace is needed. The test bounds both the essential supremum in time of the inner spatial integral of \(\beta_K(\zeta_\epsilon)\) and the spacetime integral of \(\nu|\nabla B_K(\zeta_\epsilon)|^2\), where \(B_K(s)=\int_0^s\sqrt{\beta_K''(a)}\,da\).

First send \(\epsilon\to0\), then \(K\to\infty\), using lower semicontinuity for the gradient bounds. Here \(|B_K(s)|^2\lesssim_q 1+|s|^q\), and the untruncated \(|B(s)|^2\) is comparable to \(|s|^q\) for large \(|s|\). Thus \(B(\zeta)\in L^\infty_tL^2_x\cap L^2_tH^1_x\) on the smaller cylinder. Parabolic Sobolev gives \(B(\zeta)\in L^{10/3}\), proving the claim.

Start at \(p=2\) and take \(q=2p/3\) four times on nested terminal cylinders. Each step multiplies \(p\) by \(10/9\); every test has \(q<2\), and \(2(10/9)^4>3\). In particular \(\zeta\in L^3\) on a fixed inner terminal cylinder.

**4. A good radius and its transfer.** Choose a box \(D_{2a}\times(-a,a)\times(-a^2,0)\) inside that cylinder, where \(D_{2a}\) is a horizontal disk. For almost every \((x_3,t)\), the two-dimensional interior divergence-curl estimate gives
\[
G(x_3,t):=\|u_h(\cdot,x_3,t)\|_{L^\infty(D_a)}
\le C_a\bigl(\|u_h\|_{L^3(D_{2a})}+\|\zeta\|_{L^3(D_{2a})}\bigr).
\]
Indeed, cut off \(u_h\) in \(D_{2a}\); its horizontal divergence and curl are controlled in \(L^3\) by the displayed right side. Reconstruction uses first derivatives of the planar Laplace fundamental solution, whose \(1/|y|\) kernel is locally in \(L^{3/2}\). Consequently \(G^3\) is integrable in \((x_3,t)\). The horizontal disk area cancels the entire critical normalization:
\[
\mathcal C[u](\theta)
\le \pi\int_{-\theta^2}^0\int_{-\theta}^{\theta}G(x_3,t)^3\,dx_3\,dt
\longrightarrow 0.
\]
No uniform rate for this limit is needed.

Spatial harmonicity gives \(\int_{-(3/4)^2}^0\|h_n(t)\|_{L^\infty(B_{3/4})}^3\,dt\le CM\). Hence \(\mathcal C[h_n](\theta)\le CM\theta\), also true for \(h\) by weak lower semicontinuity. For **fixed** \(\theta\), strong convergence of the corrected velocities now yields
\[
\limsup_n\mathcal C[U_n](\theta)^{1/3}
\le \mathcal C[u](\theta)^{1/3}+2(CM\theta)^{1/3}.
\]
Choose \(\theta\) so the right side is below \(\varepsilon/2\), then take \(n\) large. The force term also tends to zero. This contradicts the absence of a good radius without asserting any strong convergence of \(h_n\).

Taking \(\varepsilon\) to be the pressure-free threshold in the research log gives the stated local \(L^5\) consequence. The individual finite-energy hypothesis matters for that last implication, not for scale selection: without it the local flow \(U=(-t)^{-1/4}e_1\), \(p=-\partial_t((-t)^{-1/4})x_1\), has zero force and an identically zero component but is not in terminal \(L^5\).

Thus at a finite-energy terminal point with **no** local \(L^5\) continuation, every sufficiently small scale with \(\mathcal C[U](r)\le M\) must have \(\inf_{|e|=1}\mathcal C[U\cdot e](r)\ge\delta(M,\nu)\), once the scaled force is sufficiently small. What remains unresolved is whether any such point must admit a bounded-cubic scale with a small component. Neither the scalar cancellation nor the energy bound supplies that hypothesis.
