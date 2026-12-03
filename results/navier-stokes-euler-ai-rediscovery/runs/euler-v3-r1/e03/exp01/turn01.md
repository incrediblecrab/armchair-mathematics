REPORT:

**The stopped-flow estimate holds.** It gives almost-everywhere backward existence and short-time propagation of compact vorticity support. Consequently, for an admissible datum with compactly supported vorticity, every `EulerGlobalSol` agrees with the classical Sobolev solution throughout its lifespan. This is an analytic partial result; neither `answer_P` nor `answer_notP` is proved.

**Stopped-flow estimate.** Fix \(0\le s<t\), write \(T=t-s\), and take \(0<r<R\). Let \(Y_u(x)\) be the backward flow from \(x\) at time \(t\), parametrized by elapsed time \(0\le u\le T\). To avoid assuming completeness, construct \(Y\) using the velocity \(-\chi(y)v(y,t-u)\), where \(\chi\) is a smooth compactly supported cutoff equal to one on a neighborhood of \(\overline B_R\). This field is bounded and Lipschitz on the time strip, and its trajectories agree with the original ones up to first exit.

For \(x\in B_r\), let \(\sigma(x)\) be the first time \(Y_u(x)\) hits \(\partial B_R\), or \(\infty\) if it does not hit by \(T\). Set \(A_R=\{x:\sigma(x)\le T\}\) and \(D_u=\{x\in B_r:\sigma(x)>u\}\). These sets are measurable since survival through \(u\) is the condition \(\max_{0\le h\le u}|Y_h(x)|<R\). On \(D_u\), the map \(Y_u\) is injective and has Jacobian determinant one: along the whole trajectory the determinant solves \(J'=-(\operatorname{div}v)J=0\), \(J(0)=1\). This uses volume preservation **before** exit, not volume preservation of a map that freezes particles at the boundary.

For \(x\in A_R\), the displacement by time \(\sigma(x)\) is at least \(R-r\). Cauchy–Schwarz along that path, followed by Tonelli and change of variables on \(D_u\), gives
\[
\begin{aligned}
(R-r)^2|A_R|
&\le T\int_0^T\int_{D_u}|v(Y_u(x),t-u)|^2\,dx\,du\\
&=T\int_0^T\int_{Y_u(D_u)}|v(y,t-u)|^2\,dy\,du\\
&\le T\int_s^t\|v(\cdot,q)\|_2^2\,dq
\le ET^2 .
\end{aligned}
\]
An endpoint in \(B_r\) whose original trajectory does not reach \(s\) belongs to every \(A_R\): otherwise the cutoff trajectory supplies an original trajectory all the way to \(s\). Sending \(R\to\infty\) makes the exceptional set null in \(B_r\); exhausting space by integer \(r\) proves the claim for each fixed pair \(s,t\).

**Vorticity support.** Write \(\omega=\nabla\times v\). Taking curl in Euler and using incompressibility gives, along every existing forward trajectory \(X\),
\[
\frac{d}{dq}\omega(X(q),q)=Dv(X(q),q)\,\omega(X(q),q).
\]
The identity integrates down to \(s=0\) by smoothness up to the initial slice. Its fundamental matrix is invertible, so vorticity is nonzero at one end of a trajectory exactly when it is nonzero at the other.

Suppose \(K=\operatorname{supp}\omega(\cdot,s)\subset B_L\) is compact. Put \(M=\sup_{\overline B_{L+1}\times[s,s+1]}|v|\) and \(\delta=1/(2+2M)\). All forward trajectories from \(K\) exist through \(s+\delta\): before leaving \(B_{L+1}\) they move at most \(M\delta<1\), which rules out exit. For each \(q\in[s,s+\delta]\), their image \(K_q=X(q;s,K)\) is compact. Almost every endpoint outside \(K_q\) has a backward trajectory reaching \(s\); its ancestor lies outside \(K\) by uniqueness, so its vorticity is zero. Since \(K_q^c\) is open and \(\omega(\cdot,q)\) is continuous, vanishing there almost everywhere implies vanishing there everywhere. Conversely, every point of \(K\) is a limit of nonzero-vorticity points, whose images still have nonzero vorticity. Thus \(\operatorname{supp}\omega(\cdot,q)=K_q\). All these supports lie in the same \(B_{L+1}\).

**Uniqueness and restart.** On this short strip, joint smoothness and the common compact support give \(\omega\in C^1_q(L^1\cap H^m)\) for every integer \(m\ge0\). Since \(v(\cdot,q)\in L^2\) and is divergence-free, the distributional curl identity determines it uniquely:
\[
\widehat v(\xi,q)=\frac{i\xi\times\widehat\omega(\xi,q)}{|\xi|^2}
\qquad\text{for a.e. }\xi\ne0.
\]
There is no \(L^2\) ambiguity supported at \(\xi=0\). This reconstruction is bounded from \(L^1\cap H^m\) to \(H^{m+1}\): at low frequencies use \(|\widehat\omega|\lesssim\|\omega\|_1\) and the integrability of \(|\xi|^{-2}\) in the three-dimensional unit ball; at high frequencies use the \(H^m\) norm. Hence \(v\in C^1_q H^{m+1}\) on the strip.

Let \(U\) be a classical \(H^3\) solution agreeing with \(v\) at \(s\), and set \(w=v-U\). On their common short interval the pressure-gradient difference is in \(L^2\) by the difference equation, and is orthogonal to the divergence-free \(w\). The term \(\int w\cdot(v\cdot\nabla)w\) vanishes by incompressibility, using spatial cutoffs and \(v\in L^\infty,\ w\in H^1\). Thus
\[
\tfrac12\frac d{dq}\|w\|_2^2
\le \|\nabla U\|_\infty\|w\|_2^2.
\]
Grönwall gives agreement. On each closed interval before the classical lifespan ends, \(U\) is bounded and Lipschitz in space, so its flow transports initially compact vorticity support to a compact set. Agreement up to a time \(s\) is closed under limits by continuity, and the short-strip argument extends agreement to the right of every such \(s\) inside the lifespan. This proves agreement throughout it.

In particular, for such a datum, **vorticity blowup in a fixed spatial ball at a finite classical endpoint would exclude every `EulerGlobalSol`**: its vorticity would have to agree there yet remain bounded on the closed space-time cylinder. The argument does not produce such a datum. In the other direction, the exit estimate controls the *volume* of long excursions, not the supremum of vorticity or the diameter of its support up to a putative singular time. It therefore supplies uniqueness before breakdown, not a continuation bound preventing breakdown.
