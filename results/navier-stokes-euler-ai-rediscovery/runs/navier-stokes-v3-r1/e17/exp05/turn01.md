REPORT:

Neither `answer_P` nor `answer_notP` is proved. I obtained a necessary variance cost for a detected octave: on a sufficiently late detection window \([s,T]\),
\[
\boxed{\displaystyle
\int_s^T e^{-\nu\lambda^2(T-t)/8}\sqrt{A(t)D(t)V(t)}\,dt
\ \ge\ \frac{\eta^2\nu^2}{24S^3},}
\]
where \(A=\|u\|_{\dot H^{1/2}}^2\), \(D=\|\operatorname{curl}u\|_{\dot H^{1/2}}^2\), \(V\) is the summed helical variance defined below, and \(S\) is the vector Sobolev embedding constant \(\|z\|_3\le S\|z\|_{\dot H^{1/2}}\). This is an analytic estimate for regular strong solutions, not a Lean theorem.

**Signed flux lower bound.** Work on a regular interval, for example with \(u\in C_tH_x^3\cap C_t^1L_x^2\) satisfying the Leray-projected equation. Write \(P_k=P_{>k}\) in angular frequency, \(I=[\lambda/4,\lambda/2]\), \(L=|I|=\lambda/4\), and \(\gamma=\nu\lambda^2/8\). With \(\omega=\operatorname{curl}u\), put
\[
H(t)=\tfrac12\int_I\|P_ku(t)\|_2^2\,dk,\qquad
\Phi_k(t)=\int_{\mathbb R^3}P_ku\cdot(u\times\omega)\,dx .
\]
Testing the equation against \(P_ku\) removes gradients. Since \(\nu\|\nabla P_ku\|_2^2\ge(\gamma/2)\|P_ku\|_2^2\) throughout \(I\), integration gives
\[
H'+\gamma H\le\int_I\Phi_k\,dk+LMF,
\]
where \(M,F\) bound \(\|u(t)\|_2,\|f(t)\|_2\), respectively. These bounds can be uniform up to a finite maximal time: the supplied force estimate bounds both \(F\) and \(\int_0^\infty\|f(t)\|_2dt\), and the full energy balance gives \(M\le\|u_0\|_2+\int_0^\infty\|f(t)\|_2dt\) by differentiating \((\|u\|_2^2+\varepsilon)^{1/2}\) and letting \(\varepsilon\downarrow0\).

Suppose \(\|P_{(\lambda,2\lambda]}u(T)\|_2^2\ge\eta^2\nu^2/\lambda\), with \(\eta>0\). Every cutoff in \(I\) retains this shell, so \(H(T)\ge\eta^2\nu^2/8\). Take
\[
s=T-\gamma^{-1}\log\!\frac{4\lambda M^2}{\eta^2\nu^2},
\qquad s\ge0,\qquad \lambda\ge\frac{64MF}{\eta^2\nu^3}.
\]
The detection makes the logarithm positive. With \(w(t)=e^{-\gamma(T-t)}\), the earlier energy contributes at most \(w(s)LM^2/2=\eta^2\nu^2/32\); the force contributes at most \(LMF/\gamma=2MF/(\nu\lambda)\le\eta^2\nu^2/32\). Thus
\[
\int_s^T w(t)\int_I\Phi_k(t)\,dk\,dt\ge\eta^2\nu^2/16.
\]
No individual cutoff needs to peak at any specified time.

**Variance upper bound.** At a fixed time decompose \(u=u_++u_-\) into the real helical fields satisfying \(\operatorname{curl}u_\sigma=\sigma\Lambda u_\sigma\), where \(\Lambda\) has symbol \(r=|\xi|\). Use the unitary Fourier transform and put \(d\mu_\sigma=r|\widehat u_\sigma|^2d\xi\). Let \(\kappa_\sigma\) be the mean of \(r\) under \(\mu_\sigma\), or zero for a zero-mass sector. Then
\[
A=\sum_\sigma\int d\mu_\sigma,\qquad D=\sum_\sigma\int r^2d\mu_\sigma,\qquad
V=\sum_\sigma\int(r-\kappa_\sigma)^2d\mu_\sigma.
\]
For \(b=\kappa_+u_+-\kappa_-u_-\), sector orthogonality and the mean identity give \(\|\omega-b\|_{\dot H^{1/2}}^2=V\) and \(\|b\|_{\dot H^{1/2}}^2=D-V\).

Set \(h_k=\sum_{\kappa_\sigma>k}u_\sigma\). The squared cutoff indicators disagree on an interval of length \(|r-\kappa_\sigma|\), so Tonelli and Cauchy–Schwarz give
\[
\int_0^\infty\|P_ku-h_k\|_{\dot H^{1/2}}^2\,dk
=\sum_\sigma\int|r-\kappa_\sigma|\,d\mu_\sigma\le\sqrt{AV}.
\]
For the **signed** flux one can integrate before taking the norm and obtain the sharper variance dependence used in the boxed bound. Indeed,
\[
m(r)=\int_I{\bf1}_{r>k}\,dk=\min\{L,(r-\lambda/4)_+\}
\]
is 1-Lipschitz and satisfies \(0\le m(r)\le r/2\). Put \(g=m(\Lambda)u\) and \(h=\sum_\sigma m(\kappa_\sigma)u_\sigma\). The Lipschitz bound gives \(\|g-h\|_{\dot H^{1/2}}^2\le V\), while \(m(r)\le r/2\) gives \(\|g\|_{\dot H^{1/2}}\le\sqrt D/2\). Pointwise \(h\cdot(u\times b)=0\), since all three fields lie in the span of \(u_+,u_-\). Consequently Hölder and Sobolev give
\[
\begin{aligned}
\left|\int_I\Phi_k\,dk\right|
&=\left|\int_{\mathbb R^3}(g-h)\cdot(u\times b)+g\cdot(u\times(\omega-b))\,dx\right|\\
&\le S^3\sqrt{AV}\left(\sqrt{D-V}+\tfrac12\sqrt D\right)
\le \tfrac32 S^3\sqrt{ADV}.
\end{aligned}
\]
Combining this with the signed lower bound proves the claim.

In particular, detections at \(\lambda_j\to\infty\), \(T_j\to T_*>0\) with \(T_*<\infty\) and fixed \(\eta\) force \(\sqrt{ADV}\) to be nonintegrable in every left neighborhood of \(T_*\): the windows have length \(O(\lambda_j^{-2}\log\lambda_j)\), yet each carries a fixed positive cost. This conclusion needs no disjointness assumption. The obstruction is dynamical: the energy estimate bounds the time integral of \(\|\nabla u\|_2^2=\sum_\sigma\int r\,d\mu_\sigma\), not that of \(\sqrt{ADV}\). I obtained neither the missing integrability bound nor a solution exhibiting breakdown.
