REPORT:

I obtained the proposed **necessary concentration condition**, by an analytic argument rather than a Lean proof. In fact, smallness on one cylinder gives an \(L^6\) spacetime bound for the rescaled \(U-z\) on the half-cylinder, which is more than the \(L^5\) needed for restart. This does not prove `answer_P` or `answer_notP`.

**Subtracting the Stokes response.** Write \(Q_r(x,s)=B_r(x)\times(s-r^2,s)\), using radii below the injectivity radius of the torus. Let
\[
z_t-\nu\Delta z+\nabla\pi=g,\qquad \operatorname{div}z=0,\qquad z(0)=a,
\]
with \(\pi\) of spatial mean zero. The Stokes energy estimates give \(Z=\|z\|_{L^\infty_tL^6_x}<\infty\). Also \(\nabla\pi=(I-\Pi)g\), so \(\|\pi\|_{L^2_tL^6_x}\le C_L\|g\|_{L^2_{t,x}}\) by Sobolev–Poincaré. Under parabolic rescaling onto \(Q_1\),
\[
\|z_r\|_{L^\infty_tL^6_x}\le r^{1/2}Z,\qquad
\|\pi_r\|_{L^2_tL^6_x}\le r^{1/2}\|\pi\|_{L^2_tL^6_x},\qquad
\|g_r\|_{L^2(Q_1)}=r^{1/2}\|g\|_{L^2(Q_r)}.
\]
The pressure bound uses the **global** spatial force norm, not a local bound for the Leray projection.

Set \(w=U-z,\ q=p-\pi,\ V=w+z\). The rescaled fields, denoted by the same letters, satisfy
\[
w_t-\nu\Delta w+\operatorname{div}(V\otimes V)+\nabla q=0,\qquad
\operatorname{div}w=\operatorname{div}z=0.
\]
All local energy calculations below can be stopped strictly before the top time, with bounds independent of the stopping time. For the periodic \(H^1\)-data mild solution they are legitimate there: on compact subintervals of its \(C_tL^4\) lifespan, the local \(H^1\) strong solution agrees by mild uniqueness and continues by the enstrophy inequality with integrable coefficient \(C_\nu\|U\|_4^8\).

**One-scale decay.** On a backward cylinder define
\[
A_\rho=\rho^{-2/3}\|w\|_{L^3(Q_\rho)}
+\rho^{-4/3}\|q-(q)_{B_\rho}(t)\|_{L^{3/2}(Q_\rho)}
+\rho^{1/2}\|z\|_{L^\infty_tL^6_x(Q_\rho)}.
\]
This is exactly \(A_1\) of the rescaled fields. Put \(A=A_1\le1\) and subtract the spatial mean of \(q\) on \(B_1\) at each time. I claim there are fixed \(\theta\in(0,1/4)\) and \(\varepsilon>0\), depending on \(\nu\), such that
\[
A\le\varepsilon\quad\Longrightarrow\quad A_\theta\le\theta^{1/3}A. \tag{1}
\]

First, testing the \(w\) equation by \(\phi w\) with a nonnegative cutoff equal to one on \(Q_{3/4}\) gives
\[
\|w\|_{L^\infty_tL^2_x(Q_{3/4})}+\|\nabla w\|_{L^2(Q_{3/4})}\le C_\nu A.
\]
Indeed, split \(V\otimes V=w\otimes V+z\otimes V\). The first tensor transports \(|w|^2/2\) against the cutoff because \(\operatorname{div}V=0\). The only remaining stress term involving \(\nabla w\) is bounded by
\[
\tfrac{\nu}{2}\int\phi|\nabla w|^2+
 C_\nu\|z\|_{L^\infty_tL^6_x}^2\|V\|_{L^2_tL^3_x}^2.
\]
The second term is \(O_\nu(A^4)\). The cutoff terms cost \(O_\nu(A^2+A^3)\), including the pressure term bounded by \(C\|q\|_{3/2}\|w\|_3\). Spatial Sobolev and interpolation now give \(\|w\|_{L^{10/3}(Q_{3/4})}\le C_\nu A\).

Extend \(F=\mathbf1_{Q_1}V\otimes V\) by zero to whole spacetime in the cylinder chart. Let \(b\) be its causal Stokes velocity with forcing \(-\operatorname{div}F\), and \(q_F=R_iR_jF_{ij}\) its pressure. Then
\[
\|q_F\|_{3/2}\le C A^2,\qquad \|b\|_{L^2(Q_1)}\le C_\nu A^2.
\]
The first estimate is spatial Calderón–Zygmund. For the second, the kernel of \(e^{\nu t\Delta}\Pi\operatorname{div}\) is bounded by \(C_\nu(|x|+\sqrt t)^{-4}\) for \(t>0\): the projection contribution is an integral of third derivatives of the Gaussian over heat times from \(\nu t\) to infinity. Truncated to \(0<t<1\), this bound is in \(L^{6/5}_{t,x}\), since its spatial \(6/5\)-power integral is \(C_\nu t^{-9/10}\). Young's convolution inequality therefore maps \(L^{3/2}\) to \(L^2\).

Now \(h=w-b\) solves homogeneous Stokes on \(Q_1\), and \(q_h=q-q_F\) is spatially harmonic there. In particular,
\[
\|\nabla q_h\|_{L^{3/2}_tL^\infty_x(Q_{3/4})}
+\|h\|_{L^\infty(Q_{1/2})}\le C_\nu A.
\]
For the first term use the interior harmonic gradient estimate on each time slice. For the second, add to \(h\) the time primitive of \(\nabla q_h\) starting at the bottom of \(Q_{3/4}\). This primitive is bounded and spatially harmonic, so the sum is caloric. Its \(L^1(Q_{3/4})\) norm is \(O_\nu(A)\) by the bounds for \(w,b\) and the primitive. The backward interior heat estimate gives the asserted supremum. Thus no smallness or time regularity of the harmonic pressure gradient was assumed separately.

On \(Q_{1/2}\), \(b=w-h\) consequently has \(L^{10/3}\) norm \(O_\nu(A)\). Interpolating with its \(O_\nu(A^2)\) bound in \(L^2\) gives \(\|b\|_{L^3(Q_{1/2})}\le C_\nu A^{7/6}\), since the interpolation weight on \(L^2\) is \(1/6\). The harmonic pressure oscillation on \(Q_\theta\) has \(L^{3/2}\) norm at most \(C_\nu\theta^3 A\): one factor \(\theta\) comes from spatial oscillation and \(\theta^2\) from the spatial \(L^{3/2}\) norm. Combining the estimates gives
\[
A_\theta\le
\big[C_\nu(\theta+\theta^{5/3})+\theta^{1/2}\big]A
+C_\nu\theta^{-2/3}A^{7/6}
+C_\nu\theta^{-4/3}A^2.
\]
Choose \(\theta\) so the bracket is at most \(\theta^{1/3}/2\), then \(\varepsilon\) so the last two terms sum to at most \(\theta^{1/3}A/2\). This proves (1).

**From decay to \(L^5\).** At every center in \(Q_{1/2}\), the radius-\(1/2\) cylinder lies in \(Q_1\) and its \(A_{1/2}\) is at most \(C A\); changing the pressure mean costs at most a factor two before rescaling. Take \(A\le\varepsilon/C\). Iterating (1) at each such center gives, for \(0<\rho\le1/2\),
\[
\|V\|_{L^3(Q_\rho)}\le C_\nu A\rho,\qquad
\int_{Q_\rho}|F|\le C_\nu A^2\rho^{11/3}.
\]
The first estimate follows at geometric radii by undoing the velocity scaling, then at intervening radii by inclusion. The second follows by Hölder since \(|Q_\rho|^{1/3}=C\rho^{5/3}\).

These estimates improve the integrability of the actual Stokes convolution \(b\). At a point in \(Q_{1/2}\), split it at backward parabolic distance \(d\le1/2\). On dyadic shells inside \(d\), the kernel bound gives a sum at most \(C_\nu d\,M|F|\), where \(M\) is the parabolic maximal operator. From \(d\) to \(1/2\), the last cylinder estimate gives a sum bounded by \(C_\nu A^2d^{-1/3}\), because each shell of radius \(\rho\) costs at most \(C_\nu A^2\rho^{11/3-4}\). The rest costs \(C_\nu\|F\|_1\). Taking \(d=\min(1/2,(A^2/M|F|)^{3/4})\), with \(d=1/2\) when the maximal function vanishes, yields
\[
|b|\le C_\nu\big(A^2+A^{3/2}(M|F|)^{1/4}\big).
\]
The parabolic maximal operator is bounded on \(L^{3/2}\), and \(\|F\|_{3/2}\le C A^2\). Hence \(\|b\|_{L^6(Q_{1/2})}\le C_\nu A^2\). Adding the bounded homogeneous part proves the one-cylinder estimate
\[
\boxed{\ \|w\|_{L^5(Q_{1/2})}\le C\|w\|_{L^6(Q_{1/2})}\le C_\nu A.\ }
\]
Also \(z\in L^6(Q_{1/2})\), so \(U\) has finite \(L^5\) norm there.

**Terminal concentration and restart.** In original variables write
\[
D(x,r)=r^{-2}\int_{Q_r(x,T)}
\bigl(|U|^3+|p-(p)_{B_r(x)}(t)|^{3/2}\bigr).
\]
The subtraction and scaling estimates give
\[
A_r\le D(x,r)^{1/3}+D(x,r)^{2/3}
+C r^{1/2}\bigl(Z+\|\pi\|_{L^2_tL^6_x}\bigr).
\]
Thus there are \(r_0>0\) and \(\eta>0\), independent of the center, such that \(r\le r_0\) and \(D(x,r)<\eta\) imply \(U\in L^5(Q_{r/2}(x,T))\). Here \(r_0\) is also chosen below the chart radius and \(\sqrt T\).

If every \(x\) admitted one such radius, finitely many of the half-radius balls would cover the torus. Taking \(\delta\) to be the minimum of their squared half-radii gives \(U\in L^5((T-\delta,T)\times\mathbb T^3)\). To see the restart explicitly, test by \(-\Delta U\) from any interior time of this slab. Spatial interpolation gives
\[
\|\nabla U\|_{10/3}\le C\|\nabla U\|_2^{2/5}\|\Delta U\|_2^{3/5}.
\]
Hölder and Young on the convection and force terms therefore give, for \(Y=\|\nabla U\|_2^2\),
\[
Y'+\nu\|\Delta U\|_2^2
\le C_\nu\|U\|_5^5Y+C_\nu\|g\|_2^2.
\]
Both coefficients are time integrable. Gronwall bounds \(Y\) through \(T\); the ordinary energy estimate bounds \(\|U\|_2\). This gives a uniform \(L^4\) restart norm. The mild contraction then has a common positive lifespan from all sufficiently late starting times: on an interval of length \(\ell\le1\), the bilinear \(C_tL^4\) operator costs \(C\ell^{1/8}\), and the linear force contribution costs \(C\ell^{1/8}\|g\|_{L^2_{t,x}}\) by the \(L^2_x\to L^4_x\) heat bound and time Cauchy–Schwarz. Restarting less than this lifespan before \(T\) contradicts first failure.

Consequently, **at a first failure time there is one point \(x_*\) with \(D(x_*,r)\ge\eta\) for every \(0<r\le r_0\)**. The line succeeds as a necessary condition. What remains missing is an estimate excluding this persistent concentration for the periodic solution, or a construction realizing breakdown for admissible whole-space data. Neither follows from the one-cylinder estimate.
