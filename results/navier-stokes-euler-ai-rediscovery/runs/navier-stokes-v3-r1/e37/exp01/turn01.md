REPORT:

**The pressure-free one-radius criterion closes for the preterminal strong solutions in the research log.** The key is to iterate with decay exponent \(3/10\), not \(1/3\). The harmonic velocity correction costs \(C_\nu\theta^{1/3}\) under contraction by \(\theta\); the constant need not be less than one. The weaker exponent \(3/10\) absorbs that constant and still gives \(U\in L^{21/4}\), which suffices for \(L^5\). This is an analytic argument, not a Lean proof of `answer_P` or `answer_notP`.

Write \(Q_r=B_r\times(-r^2,0)\), translating the top center as needed, and set
\[
Y(r)=r^{-2/3}\|U\|_{L^3(Q_r)}+r^{1/2}\|g\|_{L^2(Q_r)}.
\]
Under \(u(y,s)=rU(x+ry,T+r^2s)\), the new force is \(r^3g(x+ry,T+r^2s)\), so \(Y(r)\) becomes \(Y(1)\). Work on the unit cylinder and write \(A=Y(1)\le1\). All energy tests below can be stopped strictly before the top time.

**1. Projected energy estimate without a pressure hypothesis.** On \(B_s\), let \(E_s F=\nabla\pi\) be the pressure projection from the steady Dirichlet Stokes problem
\[
-\Delta v+\nabla\pi=F,\qquad \operatorname{div}v=0,\qquad v|_{\partial B_s}=0,\qquad \int_{B_s}\pi=0.
\]
Use the standard ball Stokes estimates \(\|\nabla\pi\|_p\le C\|F\|_p\) for \(L^p\) data and \(\|\pi\|_p\le C\|F\|_{W^{-1,p}}\) for distributional data, with \(1<p<\infty\). The constants are uniform for \(1/2\le s\le1\). This projection fixes gradients.

Put \(h_s=E_su\) and \(w_s=u-h_s\). Taking divergence in the steady problem shows that the potential of \(h_s\) is harmonic, since \(\operatorname{div}u=0\). Thus \(h_s,w_s\) are divergence-free, \(\Delta h_s=0\), and \(\|h_s(t)\|_3\le C\|u(t)\|_{L^3(B_s)}\). Applying \(I-E_s\) to the evolution gives
\[
\partial_t w_s-\nu\Delta w_s+(u\cdot\nabla)w_s+\nabla q_s
=g-(u\cdot\nabla)h_s.
\]
Here \(q_s=q_\Delta+q_F+q_g\) consists of the normalized Stokes pressures of \(\nu\Delta u,-\operatorname{div}(u\otimes u),g\), respectively. In particular, at each time,
\[
\|q_\Delta\|_2\le C\nu\|\nabla u\|_2,\qquad
\|q_F\|_{3/2}\le C\|u\|_3^2,\qquad
\|q_g\|_2\le C\|g\|_2 .
\]
The original pressure has disappeared. The first bound is not yet small.

For a nonnegative interior cutoff \(\phi\), testing by \(w_s\phi\) gives, with spatial integrals over \(B_s\),
\[
\begin{aligned}
\tfrac12\tfrac d{dt}\int |w_s|^2\phi+\nu\int|\nabla w_s|^2\phi
={}&\tfrac12\int |w_s|^2(\partial_t+\nu\Delta)\phi
+\tfrac12\int |w_s|^2u\cdot\nabla\phi\\
&+\int q_sw_s\cdot\nabla\phi
+\int \big(g-(u\cdot\nabla)h_s\big)\cdot w_s\phi .
\end{aligned}
\]
To see how the viscous pressure is absorbed, fix \(1/2\le\rho<s\le1\), put \(d=s-\rho\), and take \(\phi=1\) on \(Q_\rho\), zero initially, supported spatially in \(B_{(s+\rho)/2}\). Its first spatial derivative costs \(C/d\), and its second spatial and first time derivatives cost \(C/d^2\). Interior harmonic estimates give
\[
\|\nabla h_s(t)\|_{L^\infty(B_{(s+\rho)/2})}
\le C d^{-2}\|u(t)\|_{L^3(B_s)} .
\]
Consequently the integrated harmonic transport term costs \(Cd^{-2}A^3\): use spatial Hölder on \(u,w_s\), then integrate \(\|u(t)\|_3^3\). The \(q_F\) and \(q_g\) terms cost \(Cd^{-1}(A^3+A^2)\). By Cauchy–Schwarz and Young, the \(q_\Delta\) term costs an arbitrarily small multiple of \(\int_{Q_s}|\nabla u|^2\) plus \(C_{\nu,\eta}d^{-2}A^2\). The other cutoff and force terms cost \(C_\nu d^{-2}(A^2+A^3)\).

Writing \(X(s)=\int_{Q_s}|\nabla u|^2\), and using \(\nabla u=\nabla w_s+\nabla h_s\) on \(Q_\rho\), this gives
\[
\sup_{-\rho^2<t<0}\|w_s(t)\|_{L^2(B_\rho)}^2+
\|\nabla w_s\|_{L^2(Q_\rho)}^2+X(\rho)
\le \eta X(s)+C_{\nu,\eta}d^{-4}(A^2+A^3).
\]
The same estimate holds with all upper times truncated. Iterate the inequality for \(X\) on radii increasing from \(7/8\) to \(1\) with successively halved gaps. Choosing \(16\eta<1\) sums the errors; the remainder tends to zero since the dissipation is finite on each truncated cylinder. The resulting bound is independent of the truncation. Thus \(X(7/8)\le C_\nu A^2\). Fix the projection on \(B_{7/8}\) from now on, dropping its subscript. Applying the estimate once more with \(\rho=3/4\), then using spatial Sobolev and time interpolation, gives
\[
\|w\|_{L^{10/3}(Q_{3/4})}\le C_\nu A,\qquad
\|q\|_{L^{3/2}(Q_{7/8})}\le C_\nu A .
\]

**2. One-step contraction.** Set \(D=Q_{7/8}\), \(F=1_Du\otimes u\), \(G=1_Dg\). Let \(b,a\) be the causal whole-space Stokes velocities driven by \(-\operatorname{div}F,G\), respectively, with pressures \(q_b,q_a\). Then
\[
\|b\|_{L^2(D)}+\|q_b\|_{L^{3/2}(D)}\le C_\nu A^2,\qquad
\|a\|_{L^\infty_tL^6_x}+\|q_a\|_{L^2_tL^6_x}\le C_\nu A .
\]
Indeed the kernel for \(b\) is bounded by \(C_\nu(|x|+\sqrt t)^{-4}\), which is in \(L^{6/5}\) for \(0<t<1\); Young's inequality maps \(F\in L^{3/2}\) into \(L^2(D)\). The pressure \(q_b\) is a double Riesz transform of \(F\). For \(a\), testing the projected linear equation by \(-\Delta a\) bounds \(\sup_t\|\nabla a(t)\|_2\); spatial Sobolev gives the velocity estimate. The same Sobolev inequality gives the pressure estimate from \(\nabla q_a=(I-\mathbb P)G\).

On \(D\), \(R=w-a-b\) solves homogeneous Stokes with spatially harmonic pressure \(q_0=q-q_a-q_b\). Its pressure norm in \(L^{3/2}(D)\) is at most \(C_\nu A\). Hence \(\nabla q_0\) on \(B_{3/4}\) has \(L^1_tL^\infty_x\) norm at most \(C_\nu A\), by interior harmonic estimates. Adding the time primitive of \(\nabla q_0\) to \(R\) gives a caloric field: the primitive is spatially harmonic. Its \(L^2(Q_{3/4})\) norm is at most \(C_\nu A\), so the backward interior heat estimate gives \(\|R\|_{L^\infty(Q_{1/2})}\le C_\nu A\), uniformly up to the open top time. Now \(b=w-a-R\) has \(L^{10/3}(Q_{1/2})\) norm at most \(C_\nu A\). Interpolating with its \(O_\nu(A^2)\) bound in \(L^2\), with weight \(1/6\) on \(L^2\), yields
\[
\|b\|_{L^3(Q_{1/2})}\le C_\nu A^{7/6}.
\]

In \(u=h+a+b+R\), use **only** \(\|h\|_{L^3_tL^\infty_x(Q_{1/2})}\le CA\) for the harmonic correction. This follows from its spatial \(L^3\) projection bound and interior harmonicity. For \(0<\theta<1/4\) the resulting estimate is
\[
Y(\theta)\le C_\nu\big(\theta^{1/3}+\theta^{1/2}+\theta\big)A
             +C_\nu\theta^{-2/3}A^{7/6}.
\]
In fact the spatial volume gives \(\|h\|_{L^3(Q_\theta)}\le C\theta A\), with **no** time gain. The \(L^\infty_tL^6_x\) estimate for \(a\) gives a scaled cost \(C_\nu\theta^{1/2}A\), the bounded remainder costs \(C_\nu\theta A\), and the force in \(Y(\theta)\) costs \(\theta^{1/2}A\).

Take \(\alpha=3/10<1/3\). Choose \(\theta\) so the linear coefficient is at most \(\theta^\alpha/2\), then choose the threshold for \(A\) so the nonlinear term is at most \(\theta^\alpha A/2\). This proves \(Y(\theta)\le\theta^\alpha Y(1)\). Reprojection on each new ball is legitimate because the contracted quantity contains only velocity and force.

**3. Recovery of \(L^5\).** At every center \(z\in Q_{1/2}\), start at radius \(1/4\), where \(Y_z(1/4)\le 4^{2/3}A\). Decrease the unit threshold by this fixed factor. Iteration, and cylinder inclusion between consecutive radii, give
\[
\|u\|_{L^3(Q_\rho(z))}\le C_\nu A\rho^{2/3+\alpha}
\quad(0<\rho\le1/4).
\]
Hölder therefore gives \(\int_{Q_\rho(z)}|F|\le C_\nu A^2\rho^{3+2\alpha}\). In the convolution for \(b(z)\), the dyadic shells inside parabolic distance \(d\le1/4\) cost \(C_\nu d\,M|F|(z)\), using the parabolic maximal function. From \(d\) to \(1/4\), each shell of radius \(\rho\) costs \(C_\nu A^2\rho^{-1+2\alpha}\), so their sum costs \(C_\nu A^2d^{-1+2\alpha}\). Larger distances cost \(C_\nu A^2\) by the \(L^1\) bound on \(F\). Balancing the first two bounds, capping \(d\) at \(1/4\), gives
\[
|b(z)|\le C_\nu\left[A^2+(A^2)^{5/7}(M|F|(z))^{2/7}\right].
\]
Since \(M\) is bounded on \(L^{3/2}\), this places \(b\) in \(L^{21/4}(Q_{1/2})\): the exponent check is \((2/7)(21/4)=3/2\).

Only now use the finite kinetic energy bound. The \(L^2\) projection estimate and interior harmonicity give \(\|h(t)\|_{L^\infty(B_{1/2})}\le C\|u(t)\|_{L^2(B_{7/8})}\), uniformly finite but not necessarily small. Thus \(h\) and \(R\) are bounded, \(a\in L^\infty_tL^6_x\), and \(b\in L^{21/4}\). Their sum belongs to \(L^{21/4}(Q_{1/2})\subset L^5(Q_{1/2})\), as claimed.

**Terminal consequence and remaining obstruction.** On the finite periodic slab, \(r^{1/2}\|g\|_{L^2(Q_r(x,T))}\le r^{1/2}\|g\|_{L^2(\mathrm{slab})}\) goes to zero uniformly in \(x\). Hence one radius with \(r^{-2}\int_{Q_r(x,T)}|U|^3<\varepsilon_\nu\) suffices once the radius is small enough. If every spatial point had such a radius, a finite cover by the half-radius balls would give \(L^5\) on a terminal slab. Testing by \(-\Delta U\) there gives an enstrophy Gronwall coefficient \(C_\nu\|U(t)\|_5^5\), which is integrable; the force contributes \(C_\nu\|g(t)\|_2^2\). The resulting uniform \(H^1\) bound permits the \(L^4\) restart from the log, contradicting first failure.

Thus at a first periodic failure there must be **one point** \(x_*\) with
\[
r^{-2}\int_{Q_r(x_*,T)}|U|^3\ge\varepsilon_\nu
\quad\text{for every sufficiently small }r,
\]
with no pressure term. The line succeeds as a concentration criterion but does not rule out that concentration: velocity of order \(r^{-1}\) on \(Q_r\) has order-one scaled cubic integral while costing only order \(r^{5/3}\) in the spacetime \(L^{10/3}\) integral. Neither direction of `Problem.P` is established.
