REPORT:

Neither `answer_P` nor `answer_notP` is established. The proposed **single-shell and signed-flux obstruction** does follow for the smooth Sobolev mild branch. Suppose its maximal time is \(0<T<\infty\), and put \(M=\sup_{r<T}\|v(r)\|_2\). This is finite by the branch energy bound, and is positive since the zero branch cannot break down. There are universal \(c,\eta>0\) such that at **every sufficiently late** \(t<T\), some dyadic \(\lambda\) satisfies
\[
\lambda\ge c\left(\frac{\nu}{(T-t)M^2}\right)^{1/3},
\qquad
\|P_{(\lambda,2\lambda]}v(t)\|_2^2
   \ge \frac{\eta^2\nu^2}{\lambda}.
\]
For that same \(\lambda\), at some strictly earlier \(\tau\),
\[
\Pi_{\lambda/2}(\tau)\ge \frac{\eta^2}{8}\nu^3\lambda,
\qquad
0<t-\tau<
\frac{2}{\nu\lambda^2}
\log\!\left(2+\frac{4\lambda M^2}{\eta^2\nu^2}\right).
\]
Here the projections are sharp Fourier cutoffs and
\(\Pi_k=-\langle(v\cdot\nabla)v,P_{>k}v\rangle_{L^2}\). The lower bound is on the **signed** transfer into frequencies above \(k\), not on its absolute value.

**Restart estimate.** Write \(s=T-t\), use heat time \(\sigma=\nu(t'-t)\), and set \(L=2\nu s\), \(S_\sigma=e^{\sigma\Delta}\). Use the local Koch–Tataru norm
\[
\|z\|_{X_L}=
\sup_{0<\sigma<L}\sqrt{\sigma}\|z(\sigma)\|_\infty+
\sup_{x,\,0<\rho^2<L}
\left(\rho^{-3}\int_0^{\rho^2}\int_{B(x,\rho)}|z(y,\sigma)|^2\,dy\,d\sigma\right)^{1/2}.
\]
The analytic input is the Koch–Tataru bilinear estimate: the heat Duhamel operator for \(\mathbb P\operatorname{div}(u\otimes w)\) has \(X_L\) norm at most \(C_B\|u\|_{X_L}\|w\|_{X_L}\), uniformly in \(L\). In heat time the nonlinearity has coefficient \(1/\nu\). Thus, for \(4C_B\epsilon<1\), contraction gives a mild solution of norm at most \(2\epsilon\nu\) whenever
\[
A(\sigma)=S_\sigma v(t)+\nu^{-1}\int_0^\sigma
 S_{\sigma-a}\mathbb P f(t+a/\nu)\,da
\quad\text{satisfies}\quad \|A\|_{X_L}\le\epsilon\nu .
\]

This restart agrees with the branch on their overlap. Initially the old branch has \(X_\ell\) norm tending to zero as \(\ell\downarrow0\), since it is bounded there. The difference estimate has multiplier at most \(C_B(2\epsilon\nu+\|v_{\rm old}\|_{X_\ell})/\nu<1\). After initial agreement, on each compact subinterval of the remaining overlap both velocities are bounded: for the restart this follows from the first term of \(X_L\). Restarting the mild identity by the semigroup law, both shifted \(X_\ell\) norms are bounded by \(C\sqrt{\ell}\) times their respective uniform bounds. Short steps therefore propagate agreement throughout the overlap. In particular the old velocity would be bounded in \(L^\infty_x\) up to \(T\), since \(T\) is interior to the restart interval. This precludes Sobolev breakdown: testing in \(H^m\), the product bound \(\|v\otimes v\|_{H^m}\le C_m\|v\|_\infty\|v\|_{H^m}\) and viscous absorption give a Gronwall bound for \(H^m\), with bounded \(H^m\) force. Taking \(m=3\) suffices for local continuation. Consequently \(\|A\|_{X_L}>\epsilon\nu\).

**Detection of one shell.** For dyadic \(R\), the low-frequency contribution to \(\|A\|_{X_L}\) is at most \(C\sqrt L\,M R^{3/2}\), by the Fourier support bound into \(L^\infty\). For the high part put
\[
g=P_{>R}v(t),\qquad H=\sup_{\lambda\ge R,\ \lambda\ {\rm dyadic}}
       \lambda^{1/2}\|P_{(\lambda,2\lambda]}v(t)\|_2 .
\]
For any dyadic \(K>0\), summing the shell \(L^\infty\) bounds below \(K\) and using orthogonality above \(K\) gives
\[
\|P_{\le K}g\|_\infty\le CHK,\qquad
\|P_{>K}g\|_2^2\le CH^2/K .
\]
For \(H>0\) and level \(a>0\), take \(K\) between \(a/(4CH)\) and \(a/(2CH)\). Chebyshev on the high part gives \(|\{|g|>a\}|\le C'H^3/a^3\); for \(H=0\) the claim is trivial. Layer-cake integration now gives \(\int_{B(x,\rho)}|g|^2\le C H^2\rho\). Jensen's inequality for the heat kernel preserves this bound uniformly over translated balls, so time integration to \(\rho^2\) bounds the second term of \(\|S_\sigma g\|_{X_L}\) by \(CH\). For the first term, the shell Fourier support bound gives
\[
\|S_\sigma g\|_\infty
 \le CH\sum_{\lambda\ge R,\ \lambda\ {\rm dyadic}}\lambda e^{-\sigma\lambda^2}
 \le C'H/\sqrt{\sigma}.
\]
Thus the full high-frequency cost is controlled by the **supremum**, without a shell-count factor.

Admissible force jets through order two give a uniform spatial \(H^2\) bound by squaring and integrating their decay estimates. The Leray projection is bounded on \(H^2\), so \(F_\infty=\sup_{r\ge0}\|\mathbb P f(r)\|_\infty<\infty\) by Sobolev embedding. The force term in \(A\) is bounded pointwise by \(LF_\infty/\nu\), hence costs at most \(CL^{3/2}F_\infty/\nu=o(1)\) in \(X_L\).

Take \(R\) to be the largest dyadic number at most \(c_0(\nu/(sM^2))^{1/3}\). For small universal \(c_0\) the low cost is at most \(\epsilon\nu/3\), and eventually so is the force cost. Since restart fails, \(CH>\epsilon\nu/3\). Choosing \(\eta<\epsilon/(3C)\) detects an actual shell with \(\lambda^{1/2}\|P_{(\lambda,2\lambda]}v(t)\|_2>\eta\nu\).

**Signed flux.** Fix this cutoff while integrating backward; it is not differentiated in time. Put \(k=\lambda/2\), \(E_k=\|P_{>k}v\|_2^2/2\), \(b=\eta^2/2\), and \(\alpha=2\nu k^2=\nu\lambda^2/2\). The projected energy identity is
\[
E_k'+\nu\|\nabla P_{>k}v\|_2^2
 =\Pi_k+\langle f,P_{>k}v\rangle .
\]
The dissipation is at least \(\alpha E_k\), and the detected shell gives \(E_k(t)\ge b\nu^2/\lambda\). Take
\[
d=\alpha^{-1}\log\!\left(2+\frac{2\lambda M^2}{b\nu^2}\right).
\]
Since \(\lambda\ge R\to\infty\), eventually \(d<t\). Multiplying by the backward exponential weight and integrating gives, with \(F_2=\sup_{r\ge0}\|f(r)\|_2\),
\[
\int_{t-d}^{t}e^{-\alpha(t-r)}\Pi_k(r)\,dr
\ge \frac{b\nu^2}{\lambda}
    -e^{-\alpha d}\frac{M^2}{2}-\frac{F_2M}{\alpha}.
\]
The old energy term is at most \(b\nu^2/(4\lambda)\) by the choice of \(d\). The force term is also eventually at most \(b\nu^2/(4\lambda)\), because it is \(O(\lambda^{-2})\). The integral is therefore at least \(b\nu^2/(2\lambda)\). The weight has mass strictly less than \(1/\alpha\), giving an interior time with \(\Pi_k(\tau)\ge\alpha b\nu^2/(2\lambda)=\eta^2\nu^3\lambda/8\).

The line succeeds as a necessary condition, but stops at an upper bound: nothing established here rules out positive transfer of this size on the detected windows. The required weighted energy transfer is of order \(\nu^2/\lambda\), summable along dyadically increasing frequencies, so the scalar energy budget alone gives no contradiction. No survival theorem or counterexample follows.
