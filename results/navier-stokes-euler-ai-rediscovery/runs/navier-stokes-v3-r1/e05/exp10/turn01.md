REPORT:

A finite-time breakdown satisfying the research log’s Fourier-tail bound **cannot have balanced zooms precompact in Schwartz space about a fixed center**. This exclusion applies to time-dependent limit trajectories; stationarity is unnecessary. It is an analytic result, not a Lean proof of `answer_P` or `answer_notP`.

**Extraction and nonvanishing.** Write \(s=T-t\), \(\tau=-\log s\), and \(V(y,\tau)=\sqrt{s}\,v(x_0+\sqrt{s}\,y,T-s)\). Suppose the late-time range of \(V\) has compact closure \(K\) in Schwartz space. On the Fourier mild branch, the projected equation is
\[
\partial_\tau V=\nu\Delta V-\tfrac12(V+y\cdot\nabla V)
-\mathbb P((V\cdot\nabla)V)+\mathbb P F_s,\qquad
F_s(y)=s^{3/2}f(x_0+\sqrt{s}\,y,T-s),
\]
where \(\mathbb P\) is the Leray projection. Admissibility bounds each spatial derivative of \(f\) uniformly in \(L^2\) near \(T\). Changing variables gives
\[
\|D_y^j F_s\|_2=s^{3/4+j/2}\|D_x^j f(\cdot,T-s)\|_2\longrightarrow0.
\]
The remaining terms are uniformly bounded in each \(H^m\) by the Schwartz bounds and boundedness of \(\mathbb P\) on \(H^m\). Thus time translates of \(V\) are equicontinuous in \(L^2\). On \(K\), the \(L^2\) and Schwartz topologies agree by compactness. Arzelà–Ascoli and diagonal extraction give \(V(\cdot,\tau_k+\sigma)\to U(\cdot,\sigma)\) locally uniformly in \(\sigma\in\mathbb R\) in Schwartz space. Passing to the time-integrated equation in each \(H^m\) gives the unforced trajectory equation, with \(U(\sigma)\in K\) for every \(\sigma\).

Set \(\chi(g)=\int |\widehat g(\xi)|/|\xi|\,d\xi\). Translation and balanced dilation preserve \(\chi\), so the reported tail lower bound gives \(\chi(V(\tau_k))\ge\nu/4\). This bound survives the limit: Cauchy–Schwarz gives
\[
|\chi(g)-\chi(h)|\le
\sqrt{2\pi^2}\left(\int (1+|\xi|^2)|\widehat{g-h}(\xi)|^2\,d\xi\right)^{1/2},
\]
since \(\int_{\mathbb R^3}|\xi|^{-2}(1+|\xi|^2)^{-1}\,d\xi=2\pi^2\). Hence \(\chi(U(0))\ge\nu/4\).

**Exterior backward uniqueness.** Undo the zoom by setting \(u(x,-s)=s^{-1/2}U(x/\sqrt{s},-\log s)\). This solves the unforced projected equation for negative times. For every \(j,N\ge0\), uniformly on \(|x|\ge1\),
\[
|D_x^ju(x,-s)|
\le C_{j,N}s^{-(j+1)/2}(1+|x|/\sqrt{s})^{-N}
\le C_{j,N}|x|^{-N}s^{(N-j-1)/2}.
\]
In particular, on \(-2\le t<0\), \(u,\nabla u\) are bounded in the exterior, and every spatial derivative tends uniformly to zero there as \(t\uparrow0\). For \(\omega=\operatorname{curl}u\),
\[
(\partial_t-\nu\Delta)\omega=(\omega\cdot\nabla)u-(u\cdot\nabla)\omega .
\]
Thus \(\partial_t\omega\) also tends uniformly to zero in the exterior. The extension \(\omega(x,0)=0\) has continuous second spatial and first time derivatives there.

Now \(w(x,\theta)=\omega(x,-\theta/\nu)\), on \(0\le\theta\le2\nu\), satisfies
\[
|(\partial_\theta+\Delta)w|\le C(|w|+|\nabla w|).
\]
Its initial trace is zero on \(|x|>1\), it has the required local parabolic Sobolev regularity, and boundedness supplies the Gaussian growth bound. These are the hypotheses of the Escauriaza–Seregin–Šverák **exterior** backward uniqueness theorem; no lateral boundary value on \(|x|=1\) is needed. It follows that \(\omega(\cdot,-1)=0\) on \(|x|>1\).

**Propagation to the nonzero slice.** Spatial analyticity at \(t=-1\) does not follow from Schwartz decay alone. Here it follows from the unforced mild equation: \(\|\widehat u(t)\|_1\) is uniformly bounded on \([-2,-1]\). Restart at \(t_0=-1-h\) in the norm \(\sup_{0\le q\le h}\|e^{q|\xi|}\widehat u(t_0+q)\|_1\). The linear term costs at most \(e^{h/(4\nu)}\|\widehat u(t_0)\|_1\). Submultiplicativity of the exponential weight and \(\sup_{\rho\ge0}\rho e^{d\rho-\nu d\rho^2}\le C_\nu d^{-1/2}\) for \(0<d\le1\) give a bilinear bound \(2C_\nu\sqrt h\). Consequently the restart contracts for sufficiently small \(h>0\), uniformly in \(t_0\), and unweighted mild uniqueness identifies it with \(u\). Exponential Fourier integrability at \(-1\) makes \(\omega(\cdot,-1)\) real analytic. Its exterior vanishing therefore extends to all of \(\mathbb R^3\). Being divergence-free and curl-free, \(u(\cdot,-1)\) has harmonic components; their spatial decay makes them zero. But \(u(\cdot,-1)=U(\cdot,0)\), contradicting \(\chi(U(0))\ge\nu/4\).

The unresolved step is **obtaining uniform localization of the zooms from admissible data at a putative breakdown**. The tail bound gives nonvanishing, not Schwartz compactness or terminal exterior decay. Without such control the backward uniqueness argument cannot start, so this line excludes the localized scenario but settles neither direction of \(P\).
