REPORT:

The proposed Fourier-tail bound holds analytically for the maximal Fourier mild branch from admissible data. With \(\widehat g(\xi)=(2\pi)^{-3}\int e^{-ix\cdot\xi}g(x)\,dx\), suppose its maximal time is \(T<\infty\) and \(0<M=\sup_{t<T}\|v(t)\|_2<\infty\). Then, for all \(t\) sufficiently close to \(T\),
\[
\boxed{\quad
\int_{|\xi|>R(t)}\frac{|\widehat v(\xi,t)|}{|\xi|}\,d\xi\ \ge\ \frac{\nu}{4},
\qquad
R(t)=\left(\frac{3\pi^2}{128}\frac{\nu}{(T-t)M^2}\right)^{1/3}.
\quad}
\]
This is a necessary condition for breakdown, not a proof of `answer_P` or `answer_notP`. No Lean proof of either theorem was obtained.

**Restart estimate.** Write \(W(g)=\|\widehat g\|_1\), and use the restart norm \(\|u\|_{X_h}=(\int_0^h W(u(r))^2\,dr)^{1/2}\), with time measured from \(t\). Let \(B(u,w)\) be the time-integrated heat evolution of the Leray-projected divergence of \(u\otimes w\). Its Fourier integrand at source time \(s\) and observation time \(r\ge s\) is bounded by
\[
|\xi|e^{-\nu(r-s)|\xi|^2} (|\widehat u(s)|*|\widehat w(s)|)(\xi).
\]
There is no convolution constant with the chosen normalization, and the projection has operator norm at most one. For each \(\xi\ne0\),
\[
\int_s^h |\xi|^2 e^{-2\nu(r-s)|\xi|^2}\,dr
=\frac{1-e^{-2\nu(h-s)|\xi|^2}}{2\nu}.
\]
At \(\xi=0\) the integrand vanishes. Minkowski in \(L^2_r\), moving the \(s,\xi\) integrations outside that norm, therefore gives, with \(k=(2\nu)^{-1/2}\),
\[
\|B(u,w)\|_{X_h}
 \le k\int_0^h W(u(s))W(w(s))\,ds
 \le k\|u\|_{X_h}\|w\|_{X_h}.
\]
Thus if the linear part of the restart has norm at most \(a\) and \(4ka<1\), the mild map contracts on the closed ball of radius \(2a\).

Take \(F=\sup_{T/2\le r\le T+1}W(f(r))\). This is finite: admissible decay bounds the spatial derivatives through order two uniformly in \(L^2\) there, and Cauchy–Schwarz with \(\langle\xi\rangle^{-2}\in L^2(\mathbb R^3)\) bounds \(W\) by the \(H^2\) norm. For a restart interval inside this time range, the projected force contribution at elapsed time \(r\) has \(W\)-norm at most \(rF\). Splitting the initial heat evolution at \(R>0\) gives the following bound on the entire linear part:
\[
a=\sqrt h\,dR^{3/2}M
 +k\int_{|\xi|>R}\frac{|\widehat v(\xi,t)|}{|\xi|}\,d\xi
 +\frac{h^{3/2}}{\sqrt3}F,
\qquad d=\frac{1}{\sqrt6\,\pi}.
\]
Indeed, the low-frequency \(L^1\) norm is at most \(|B_R|^{1/2}(2\pi)^{-3/2}M=dR^{3/2}M\) by Plancherel. At each high frequency the heat multiplier has \(L^2_r\) norm at most \(k/|\xi|\), so Minkowski gives the middle term.

**Why the restart continues the same smooth branch.** Two \(X_h\) mild solutions with the same data agree, even if only one was constructed in the contraction ball. Subdivide their common interval so that on each piece \(I\), \(k(\|u\|_{X(I)}+\|w\|_{X(I)})<1\); this is possible by absolute continuity of the squared norms. If they agree before \(I\), the earlier history cancels in the difference equation. The bilinear estimate on \(I\) then forces \(\|u-w\|_{X(I)}=0\). This proves agreement on every compact overlap with the original branch.

To verify smooth continuation rather than merely agreement before \(T\), fix an integer \(m\ge2\). Local \(C_tH^m\) existence has a lifespan bounded below in terms of \(\nu,m\), the initial \(H^m\) norm and a local uniform force \(H^m\) bound: the heat mild map in \(C_tH^m\) has bilinear norm at most \(C_m\sqrt{h/\nu}\) by the \(H^m\) algebra estimate and \(\sup_\xi|\xi|e^{-\nu r|\xi|^2}=(2e\nu r)^{-1/2}\). On this solution, writing \(E_m=\|u\|_{H^m}^2\), one has
\[
E_m'\le \bigl(1+C_m^2 W(u)^2/\nu\bigr)E_m+\|f\|_{H^m}^2.
\]
In fact \(\|u\otimes u\|_{H^m}\le C_m W(u)\|u\|_{H^m}\) by distributing the Fourier weight onto the two convolution factors and using Young’s inequality. In the energy pairing the divergence puts one derivative on the test velocity; Young’s inequality then absorbs its squared norm into viscosity. Equivalently, one can test with a Fourier cutoff and pass to the limit in the integrated inequality.

The admissible data have all these finite Sobolev norms. On compact intervals of the original \(C_tW\) branch, agreement and Gronwall propagate each \(H^m\) norm from the initial data. At restart, the local \(H^m\) solution likewise agrees with the \(X_h\) fixed point while it exists, since \(H^m\) embeds into Fourier \(L^1\). If its lifespan ended at or before \(t+h\), the fixed point’s finite \(\int W^2\) would give a uniform \(H^m\) bound by Gronwall. Restarting just before that endpoint with the uniform local lifespan contradicts maximality. This works for every \(m\), and uniqueness identifies the representatives. The projected equation then gives time smoothness by differentiation; the smooth pressure gradient is the complementary projection of \(f-\operatorname{div}(u\otimes u)\). Thus a successful restart with \(t+h>T\) really does continue the smooth velocity across \(T\).

**Choice of radius.** Set \(h=2(T-t)\) and take the displayed \(R(t)\). The low-frequency cost is exactly \(\sqrt{2\nu}/16\). For all sufficiently late \(t\), the force cost is at most \(\sqrt{2\nu}/16\). If the weighted tail were strictly less than \(\nu/4\), its cost would be strictly less than \(\sqrt{2\nu}/8\). Adding gives \(a<\sqrt{2\nu}/4=1/(4k)\), hence continuation beyond \(T\), a contradiction.

**Where the line stops.** Energy and finite integrated dissipation do not force this tail to be small. For example, take a nonzero divergence-free Schwartz field \(U\) with Fourier support in \(1<|\xi|<2\), and set \(u(x,t)=\lambda U(\lambda x)\), \(\lambda=(T-t)^{-1/2}\). Its squared \(L^2\) norm scales as \(\lambda^{-1}\), and its squared gradient norm scales as \(\lambda\), integrable in time near \(T\). Yet \(R(t)/\lambda\to0\), so its weighted tail eventually equals \(\int|\widehat U(\eta)|/|\eta|\,d\eta\), which can exceed \(\nu/4\) by amplitude scaling. This field is not asserted to solve the equation. It shows why the restart criterion succeeds as a concentration test but does not, with the supplied energy bounds, rule out breakdown.
