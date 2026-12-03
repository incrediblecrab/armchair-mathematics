REPORT:

On the maximal Fourier mild branch, the tail theorem in the research log implies both proposed lower bounds. In fact, the Lorentz lower bound holds for the **high-frequency part of the projected nonlinearity alone**. Neither `answer_P` nor `answer_notP` is proved; the results below are analytic, not Lean-verified.

Suppose the branch ends at finite \(T\), with \(0<M=\sup_{r<T}\|v(r)\|_2<\infty\). Write \(s=T-t\), take \(R=(3\pi^2\nu/(128sM^2))^{1/3}\), and set \(\delta=\log(2+R)/(\nu R^2)\), \(I_t=(t-\delta,t)\). Since \(\delta\to0\), this window lies inside the branch for all sufficiently late \(t\). Put \(G=\Pi(v\times\operatorname{curl}v)\) and define
\[
 Q_R(u,g)=\int_{|\xi|>R}e^{-\nu u|\xi|^2}\frac{|\widehat g(\xi)|}{|\xi|}\,d\xi,
 \qquad D(t)=\int_0^\delta Q_R(u,G(t-u))\,du .
\]

**Regeneration estimate.** With the Fourier normalization in the log, Cauchy–Schwarz and Plancherel give, for \(u>0\),
\[
 Q_R(u,g)\le (2\pi)^{-3/2}\|g\|_2
 \left(4\pi\int_R^\infty e^{-2\nu u\rho^2}\,d\rho\right)^{1/2}
 \le C_0\|g\|_2(\nu u)^{-1/4}e^{-\nu uR^2/2},
 \qquad C_0=\frac1{2\pi^{3/4}}.
\]
The last step bounds one Gaussian factor by \(e^{-\nu uR^2}\) and integrates the other over \([0,\infty)\).

The projected equation is \(\partial_t v-\nu\Delta v=G+\Pi f\), since \((v\cdot\nabla)v=\nabla(|v|^2/2)-v\times\operatorname{curl}v\). Duhamel from \(t-\delta\) and the triangle inequality therefore bound \(Q_R(0,v(t))\) by the sum of the old-slice cost, \(D(t)\), and the force cost. Let \(A=\sup_{0\le r<T}\|f(r)\|_2\), finite by `force_slice_L2_bound`. Using \(\|\Pi f(r)\|_2\le A\) and the logged lower bound \(Q_R(0,v(t))\ge\nu/4\) gives
\[
 D(t)\ge \frac{\nu}{4}
 -C_0 M\sqrt{\frac{R}{2+R}}\,(\log(2+R))^{-1/4}
 -\frac{4C_0}{3}A\nu^{-1/4}\delta^{3/4}.
\]
The first error is the kernel estimate at \(u=\delta\); the second integrates \(u^{-1/4}\) over the window. Both vanish. Thus \(\liminf_{t\uparrow T}D(t)\ge\nu/4\).

**Lorentz consequence.** Let \(P_{>R}\) be the Fourier cutoff to \(|\xi|>R\), and set \(h(r)=\|P_{>R}G(r)\|_2\) on \(I_t\). The cutoff leaves \(Q_R\) unchanged. Dropping the exponential gain in the kernel estimate and applying the rearrangement inequality gives
\[
 D(t)\le C_0\nu^{-1/4}\int_0^\delta u^{-1/4}h(t-u)\,du
 \le C_0\nu^{-1/4}\int_0^\delta u^{-1/4}h^*(u)\,du .
\]
The last integral is the \(L^{4/3,1}\) norm in the convention \(\int u^{3/4}h^*(u)\,du/u\). Consequently,
\[
 \liminf_{t\uparrow T}
 \|P_{>R(t)}G\|_{L^{4/3,1}(I_t;L_x^2)}
 \ge \frac{\pi^{3/4}}2\,\nu^{5/4}.
\]
In particular, \(G\) cannot belong to \(L^{4/3,1}_tL_x^2\) on any terminal interval: otherwise the window norm would be bounded by the integral of its terminal-interval rearrangement over \((0,\delta)\) with weight \(u^{-1/4}\), which tends to zero.

**Why this does not settle regularity.** Even the exact scalar energy balance permits the unsigned regeneration cost \(D(t)\) to diverge. To see this, choose divergence-free \(U\in C_c^\infty(\mathbb R^3)\) with \(H=\Pi(U\times\operatorname{curl}U)\ne0\). For an explicit choice, take \(U=(\partial_2\psi,-\partial_1\psi,0)\) with compactly supported smooth \(\psi=x_1^2x_2\) near \((1,1,0)\). There the third curl component of \(U\times\operatorname{curl}U\) is \(-4x_1x_2\), which projection cannot remove. Dilate \(U\) spatially so \(\|U\|_2^2=4\nu\|\nabla U\|_2^2\); under \(U(x/L)\) the two squared norms scale by \(L^3\) and \(L\).

Set \(w(x,r)=(T-r)^{-1/2}U(x/\sqrt{T-r})\). Its squared \(L^2\) and gradient norms are respectively \((T-r)^{1/2}\|U\|_2^2\) and \((T-r)^{-1/2}\|\nabla U\|_2^2\), so it satisfies the unforced scalar energy identity. Yet its projected nonlinearity has Fourier transform \(\widehat H(\sqrt{s+u}\,\xi)\) at \(r=t-u\), by dilation invariance of \(\Pi\). Choose \(0<a<b\) with \(B=\int_{a<|\eta|<b}|\widehat H(\eta)|/|\eta|\,d\eta>0\). For \(0<u<a^2/(4R^2)\), this annulus in \(\eta=\sqrt{s+u}\,\xi\) lies above the cutoff in \(\xi\) for all late \(t\), since \(sR^2\to0\). These elapsed times lie in the window since \(\delta R^2\to\infty\). The heat multiplier there is at least \(e^{-\nu b^2}\), and \(d\xi/|\xi|=(s+u)^{-1}d\eta/|\eta|\). Hence
\[
 D_w(t)\ge B e^{-\nu b^2}\log\!\left(1+\frac{a^2}{4sR^2}\right)\longrightarrow\infty .
\]

This test field is not a Navier–Stokes counterexample. It shows exactly where the line stops: the window bound is a continuation criterion, but small projected transfer on even one sequence of late windows requires information beyond the scalar energy balance.
