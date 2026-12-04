REPORT:

The forced epsilon-regularity test closes conditionally. Its decisive constraint is \(M\delta^2\le \eta^3\), where \(M=\|w\|_\infty\) and \(\eta\) is a universal small constant. I found a fixed-data obstruction to deriving this constraint from Galerkin **energy bounds alone**: even band-limited trials with the same smooth initial datum, exact unforced energy equality, and strong convergence in both error norms can fail the radius test on every slab ending at one finite deadline. The trials in this obstruction are not solutions of the Galerkin equations. Neither `answer_P` nor `answer_notP` is proved; the results below are analytic, not Lean-verified.

**Relative energy.** Set \(\tau=\nu t\), \(U(x,\tau)=\nu^{-1}v(x,\tau/\nu)\), and scale pressure and force by \(\nu^{-2}\) at the same arguments. This gives viscosity one. Write \(g=\mathbb P F\) for the projected rescaled force, absorbing the gradient part into the pressure. On each finite slab \(g\) is bounded: \(\mathbb P\) is bounded on \(H^2_x\), the force assumptions bound \(F\) uniformly there, and \(H^2(\mathbb R^3)\hookrightarrow L^\infty\). This avoids assuming that \(\mathbb P\) is bounded on \(L^\infty\).

Take a whole-space suitable Leray–Hopf solution \(u\) with canonical projected-equation pressure on \(I=[a,b]\), starting at a time where its energy inequality holds. For a smooth solenoidal finite-energy trial \(w\) usable as a test field, put
\[
e=u-w,\quad \rho=\partial_t w-\Delta w+\mathbb P\operatorname{div}(w\otimes w)-g,\quad
s(t)=\|\operatorname{sym}\nabla w(t)\|_\infty .
\]
Writing \(Y=\|e\|_2^2\), \(Z=\|\nabla e\|_2^2\), the relative energy inequality gives
\[
Y(t)+\int_a^t Z\le Y(a)+\int_a^t(2sY+\|\rho\|_{\dot H^{-1}}^2).
\]
Indeed, subtracting the cross term obtained by testing against \(w\) leaves the convection term \(-\int e_i e_j\partial_j w_i\), bounded above by \(sY\); the residual pairing costs at most \((Z+\|\rho\|_{\dot H^{-1}}^2)/2\). Gronwall applied to \(Y(t)+\int_a^t Z\) therefore gives
\[
\delta:=\|e\|_{L^\infty_I L^2_x}+\|\nabla e\|_{L^2_{I,x}}
\le 2e^{\int_I s}\bigl(Y(a)+\|\rho\|_{L^2_I\dot H^{-1}}^2\bigr)^{1/2}.
\]

**The cylinder test.** On a backward cylinder \(Q_r=B_r\times(t_0-r^2,t_0)\) contained in the slab, set \(d=\delta/\sqrt r\), \(m=rM\). Decompose the pressure \(q=R_iR_j(u_i u_j)\) according to \(u=w+e\). Subtract spatial ball means at each time. The bounds, with the integrals divided by \(r^2\), are
\[
\begin{array}{c|c}
\text{integrand} & \text{bound up to a universal factor}\\ \hline
|u|^3 & d^3+m^3\\
|q_{ee}-(q_{ee})_{B_r}|^{3/2} & d^3\\
|q_{we+ew}-(q_{we+ew})_{B_r}|^{3/2} & (md)^{3/2}\\
|q_{ww}-(q_{ww})_{B_r}|^{3/2} & m^3 .
\end{array}
\]
For the first two bounds, energy interpolation gives \(\|e\|_{10/3}\lesssim\delta\), and the spatial Riesz transforms give \(\|q_{ee}\|_{5/3}\lesssim\delta^2\). Hölder contributes \(|Q_r|^{1/10}\lesssim r^{1/2}\) in both integrals. For mixed pressure, \(\|q_{we+ew}\|_{L^\infty_tL^2_x}\lesssim M\delta\), so spatial Hölder contributes \(|B_r|^{1/4}(M\delta)^{3/2}\) after time integration and division by \(r^2\). Subtracting a ball mean costs at most a factor two in each local norm. Finally, \(\|q_{ww}\|_{L^\infty_t\mathrm{BMO}_x}\lesssim M^2\); John–Nirenberg bounds its mean \(3/2\)-power oscillation by \(CM^3\).

The force on the rescaled unit cylinder has sup norm at most \(r^3G\), \(G=\|g\|_\infty\). Thus the bounded-force interior epsilon-regularity criterion applies if \(d,m,r^3G\le\eta\), choosing \(\eta>0\) universally small. If the solution is initially known smooth through \(a+h\), take a radius cap \(0<R\le\min(\sqrt h,\sqrt{b-a})\). The known interval covers the first \(r^2\) units of time; every later cylinder top through \(b\) has its entire backward cylinder in the slab. The resulting interior velocity bounds are uniform in the spatial center and up to the terminal time from below.

There exists a passing \(0<r\le R\) **if and only if**
\[
\delta^2\le\eta^2R,\qquad M\delta^2\le\eta^3,\qquad G\delta^6\le\eta^7.
\]
Indeed, for \(\delta>0\) the smallest admissible radius for the error is \(r=\delta^2/\eta^2\), and both other tests worsen with increasing radius. For \(\delta=0\) any sufficiently small positive radius works.

**Restart versus reaching the restart.** There is a finite late restart deadline from ordinary energy estimates. In fact, with \(K=\|u\|_{L^\infty L^2}\) and \(D=\int_0^\infty\|\nabla u\|_2^2\), interpolation gives \(\int_0^\infty\|u\|_3^4\le C K^2D\). Both energy quantities are bounded from the data since \(g\in L^1_tL^2_x\). Also \(g\in L^1_tL^3_x\) by force decay and \(L^3\)-boundedness of \(\mathbb P\). Choose \(t_f\) so the latter tail is less than half the small-data restart threshold \(\kappa\). Any interval after \(t_f\) of length greater than \(16CK^2D/\kappa^4\) then contains a good energy time with \(\|u(t)\|_3<\kappa/2\), sufficient for the small-data mild restart. This controls the future of that time, not the intervening interval.

For actual sharp Fourier Galerkin trials, the residual is
\[
\rho_N=(1-\Pi_N)\bigl(\mathbb P\operatorname{div}(w_N\otimes w_N)-g\bigr).
\]
The energy estimate gives only
\[
\|\mathbb P\operatorname{div}(w_N\otimes w_N)\|_{\dot H^{-1}}
\lesssim\|w_N\|_4^2
\lesssim\|w_N\|_2^{1/2}\|\nabla w_N\|_2^{3/2},
\]
whose right side is bounded in \(L^{4/3}_t\), not \(L^2_t\). The direct Bernstein strain bound also costs \(CN^{3/2}|I|^{1/2}\|\nabla w_N\|_{L^2_{t,x}}\) in the Gronwall exponent.

**Fixed-data obstruction at the level of these bounds.** Here is why even qualitative strong energy convergence would not supply the missing radius. Set the deadline to \(1\), \(\lambda_k=2^k\) for \(k\ge1\), and choose a smooth bump \(\chi\) supported in \((1,2)\) with maximum one. Choose a real solenoidal Schwartz field \(\psi\) with Fourier support in \(1<|\xi|<3/2\) and \(\psi(0)\ne0\) (translate a nonzero band-limited curl). Define one fixed packet train
\[
H(t,x)=A\sum_{k\ge1}\chi(\lambda_k^2(1-t))\,\lambda_k\psi(\lambda_k x).
\]
The time supports are disjoint. Packet \(k\) has peak squared \(L^2\) norm \(A^2\|\psi\|_2^2/\lambda_k\) and integrated squared gradient \(A^2\|\chi\|_2^2\|\nabla\psi\|_2^2/\lambda_k\). Thus the train is continuous into \(L^2\) at \(1\), with value zero there, and its energy-norm tail tends to zero.

One can impose the exact scalar Galerkin energy identity without removing the obstruction. Write \(H_N=\Pi_N H\), allowing \(N=\infty\) for the full train. Choose a real solenoidal Schwartz field \(\phi\) supported in frequency below one, with \(\|\phi\|_2=1\) and \(\phi(0)=0\), for instance a normalized nonzero curl of an even band-limited vector field. Put \(c=\|\nabla\phi\|_2^2,\ E_N=\|H_N\|_2^2,\ D_N=\|\nabla H_N\|_2^2\), and solve
\[
b_N'+2cb_N=-E_N'-2D_N,\qquad b_N(0)=B.
\]
On packet \(k\), the total variation of \(E_N\) is at most \(A^2\|\psi\|_2^2\operatorname{Var}(\chi^2)/\lambda_k\); projection also cannot increase integrated dissipation. Hence \(\int_0^1(|E_N'|+2D_N)\) is uniformly bounded. The integrating factor \(e^{2ct}\) shows that one sufficiently large \(B\) keeps every \(b_N\) uniformly positive. By disjoint Fourier supports,
\[
W_N=\sqrt{b_N}\,\phi+H_N,\qquad
\|W_N(t)\|_2^2+2\int_0^t\|\nabla W_N\|_2^2=B .
\]
All trials have the same admissible initial datum \(\sqrt B\,\phi\). Moreover \(W_N\to W_\infty\) strongly in both error norms: the omitted packet costs are summable, and the same summable variation and dissipation bounds give \(b_N\to b_\infty\) uniformly by the integrating-factor formula.

Now take **any** terminal slab \([a,1]\), \(0\le a<1\). Let \(j\) be the first index with \(2/\lambda_j^2\le1-a\). Then \(2\le\lambda_j^2(1-a)\le8\), and all packets from \(j\) onward occur fully in the slab. Let \(\delta_N\) be the actual energy-norm error against \(W_\infty\) there.

- If \(N<2\lambda_j\), packet \(j+1\) is entirely omitted. By Fourier orthogonality, for every \(r^2\le1-a\),
  \[
  \frac{\delta_N}{\sqrt r}\ge
  \frac{A\|\psi\|_2}{\sqrt{2\lambda_j}(1-a)^{1/4}}
  \ge \frac{A\|\psi\|_2}{\sqrt2\,8^{1/4}}.
  \]
- Otherwise choose \(k\) with \(\lambda_k\le N<\lambda_{k+1}\). Packet \(k-1\) is fully retained and packet \(k+1\) fully omitted. At the retained peak evaluate at \(x=0\), where the background vanishes. At the omitted peak use \(L^2\) orthogonality. This gives
  \[
  \|W_N\|_\infty\,\delta_N^2
  \ge A^3|\psi(0)|\|\psi\|_2^2\,\frac{\lambda_{k-1}}{\lambda_{k+1}}
  =\tfrac14 A^3|\psi(0)|\|\psi\|_2^2 .
  \]

Fixing \(A\) large once defeats the test for every cutoff and every such slab, even with no force term in the radius test. This rules out the inference from fixed initial data, scalar energy equality, and qualitative energy convergence to a passing radius. It does **not** rule out an estimate using the Galerkin evolution itself: the constructed trials obey the scalar equality, not that evolution. No evolution-specific bound making the relative error beat the trial amplitude before restart was established.
