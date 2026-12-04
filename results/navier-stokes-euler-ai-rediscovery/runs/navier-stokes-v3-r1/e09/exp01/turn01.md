REPORT:

The proposed pressure estimate holds, and the integrated boundary flux tends to zero. Consequently, any `NSGlobalSol` witness is a Leray–Hopf solution and agrees with the strong branch for as long as that branch exists. This excludes an alternative smooth witness at a finite singular center. It does **not** prove `answer_P` or `answer_notP`: the argument neither prevents such a center nor produces data with one. The results below are analytic, not Lean-verified.

**Pressure recovery.** Fix a finite interval \([0,T]\) and a putative witness. Write \(M=\sup_{0\le t\le T}\|v(t)\|_2<\infty\), \(q_{ij}=v_i v_j\), and \(\pi=\sum_{ij}R_iR_j q_{ij}\), where \(R_i\) is the \(i\)-th Riesz transform. This defines \(\pi\) without assuming pressure decay: \(q_{ij}\in L^\infty_tL^1_x\subset L^\infty_tH^{-2}_x\), since its spatial Fourier transform is bounded and \((1+|\xi|^2)^{-2}\) is integrable in three dimensions. The double Riesz multiplier is bounded on \(H^{-2}\).

Let \(\mathbb P\) be the Leray projector and choose the force pressure \(p_f\in\dot H^1\) with \(\nabla p_f=(I-\mathbb P)f\). The supplied force estimate gives \(f\in L^\infty_tL^2_x\). Taking the divergence of the equation gives
\[
\Delta p=\operatorname{div}f-\partial_i\partial_j q_{ij}
        =\Delta(p_f+\pi).
\]
The important point is to remove the harmonic remainder **without** assuming that the original \(p\) is tempered. For \(\eta\in C_c^\infty(0,T)\), the momentum equation gives
\[
\int\eta\,\nabla(p-p_f-\pi)\,dt
=\int\eta'v\,dt+\nu\Delta\int\eta v\,dt
-\operatorname{div}\int\eta q\,dt
+\int\eta\,\mathbb P f\,dt-\nabla\int\eta\pi\,dt .
\]
The right side belongs to \(H^{-3}(\mathbb R^3)\). The left side is spatially harmonic, so its Fourier transform is supported at \(\{0\}\). An \(H^{-3}\) Fourier transform is a weighted \(L^2\) function and cannot be nonzero on that null set. Thus the remainder gradient vanishes for every time test. In space-time distributions one may use pressure \(\pi\) and force \(\mathbb P f\); the removed pressure is \(p_f\) plus a spatial constant depending on time.

**Cutoff estimate.** Take \(0\le\psi\le1\) smooth, compactly supported, and equal to one on \(B_1\). Set \(\theta(x)=\psi(x/R)\) and \(G=\|\nabla(\theta^2v)\|_2\) at a fixed time. Sobolev and Hölder give
\[
\|\theta^3|v|^2\|_2
 \le \|\theta^2v\|_6^{3/2}\|v\|_2^{1/2}
 \le C G^{3/2}M^{1/2}.
\]
This bounds the \(L^2\) norm of \(R_iR_j(\theta^3q_{ij})\).

For the commutator, put \(b=\theta(y)\), \(d=\theta(x)-\theta(y)\), \(r=|x-y|\). Then
\[
\theta(x)^3-\theta(y)^3=3b^2d+3bd^2+d^3,\qquad
|d|\le C\min(1,r/R).
\]
The local delta term of the double Riesz kernel cancels; its off-diagonal kernel is bounded by \(Cr^{-3}\). The difference makes the commutator integral absolutely convergent at the diagonal by local smoothness, and \(q\in L^1\) controls the far integral. The first term is dominated by \(C R^{-1}I_1(\theta^2|v|^2)\). By Hardy–Littlewood–Sobolev \(I_1:L^{6/5}\to L^2\), and
\[
\|\theta^2|v|^2\|_{6/5}
 \le M\|\theta^2v\|_3
 \le M\|\theta^2v\|_2^{1/2}\|\theta^2v\|_6^{1/2}
 \le C M^{3/2}G^{1/2}.
\]
The other two terms are dominated by \(C k_R*|v|^2\), where \(k_R(z)=|z|^{-3}\min(1,|z|/R)^2\). Its squared \(L^2\) norm is exactly
\[
4\pi\left(R^{-4}\int_0^R dr+\int_R^\infty r^{-4}\,dr\right)
=\frac{16\pi}{3R^3}.
\]
Young’s convolution inequality therefore gives the requested estimate:
\[
\boxed{\ \|\theta^3\pi\|_2\le C\left(
 M^{1/2}G^{3/2}+R^{-1}M^{3/2}G^{1/2}+R^{-3/2}M^2\right).\ }
\]

**Dissipation and vanishing flux.** Testing against \(\theta^4v\) and integrating by parts in space gives
\[
\tfrac12\frac d{dt}\|\theta^2v\|_2^2+\nu G^2
=\nu\int|\nabla(\theta^2)|^2|v|^2
 +F_R+\int\theta^4v\cdot\mathbb P f,\qquad
F_R=\int(\tfrac12|v|^2+\pi)v\cdot\nabla(\theta^4).
\]
This is a compactly supported test; no global gradient bound has been used. Since \(|\nabla(\theta^4)|\le C\theta^3/R\), the two cutoff estimates above give
\[
|F_R|\le C\left(R^{-1}M^{3/2}G^{3/2}
 +R^{-2}M^{5/2}G^{1/2}+R^{-5/2}M^3\right).
\]
Young’s inequality with exponent pairs \((4/3,4)\) and \((4,4/3)\) bounds this by
\[
\tfrac{\nu}{2}G^2+C\left(\nu^{-3}R^{-4}M^6+
 \nu^{-1/3}R^{-8/3}M^{10/3}+R^{-5/2}M^3\right).
\]
The viscous cutoff error is at most \(C\nu M^2/R^2\), and the force term at most \(M\|f(t)\|_2\). Integrating gives \(D_T:=\sup_{R\ge1}\int_0^T G^2\,dt<\infty\). Returning to the estimate **before** Young absorption now yields
\[
\int_0^T|F_R|\,dt\le C\left(
R^{-1}M^{3/2}T^{1/4}D_T^{3/4}
+R^{-2}M^{5/2}T^{3/4}D_T^{1/4}
+R^{-5/2}M^3T\right)\longrightarrow0.
\]

Because \(\theta=1\) on \(B_R\), exhaustion gives \(\nabla v\in L^2_{t,x}\). In fact \(\nabla(\theta^2v)\to\nabla v\) strongly there: use dominated convergence on \(\theta^2\nabla v\) and the bound \(CM\sqrt T/R\) on \(v\nabla(\theta^2)\). Passing to the limit in the integrated cutoff identity gives, for every \(0\le s\le t\le T\),
\[
\tfrac12\|v(t)\|_2^2+\nu\int_s^t\|\nabla v\|_2^2
=\tfrac12\|v(s)\|_2^2+\int_s^t\langle v,f\rangle .
\]
Here \(\langle v,\mathbb P f\rangle=\langle v,f\rangle\) by solenoidality. The endpoints, including \(s=0\), follow from local smoothness before removing the cutoff. Local smoothness and the uniform \(L^2\) bound give weak \(L^2\) continuity by density; the energy identity then gives strong \(L^2\) continuity.

Thus weak–strong uniqueness applies. On each compact interval before strong-branch breakdown, the strong velocity \(u\) belongs to \(L^2_tL^\infty_x\). For \(z=v-u\), the relative energy inequality has zero initial term and its nonlinear term is bounded by \(\int\|u\|_\infty\|z\|_2\|\nabla z\|_2\,dt\); absorption and Gronwall give \(z=0\). Smoothness makes the agreement pointwise. If \(u\) had a finite singular center, a global witness \(v\) would therefore agree with it before the singular time while remaining smooth and bounded on a compact neighborhood through that center, a contradiction.

The cutoff argument succeeds at witness exclusion. Its limit is that the resulting dissipation bound is only an energy-class bound; it supplies neither a continuation estimate for arbitrary admissible data nor an example of breakdown.
