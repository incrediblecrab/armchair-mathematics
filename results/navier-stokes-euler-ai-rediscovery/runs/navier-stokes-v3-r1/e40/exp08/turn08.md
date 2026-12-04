REPORT:

Neither `answer_P` nor `answer_notP` is proved. The localization argument gives a **conditional concentration estimate on the same cylinder**: given interior energy bounds for the corrected velocity and a terminal scaled \(L^3\) lower bound \(\delta\), one of \(J\) intermediate dyadic bands has scaled \(L^3\) norm at least \(\delta/(2J)\). The radius and \(J\) depend only on \(\delta\) and the interior bounds. The argument does not produce a scale with those bounds.

**Setup.** Rescale the candidate cylinder centered at \((x_0,t_0)\) by \(U(y,s)=r\,u(x_0+ry,t_0+r^2s)\). Write \(Q_\rho=B_\rho(0)\times(-\rho^2,0)\) and
\[
N_\rho(a)=\rho^{-2/3}\|a\|_{L^3(Q_\rho)}.
\]
Let \(I=(-1/4,0)\), let \(h\) be the harmonic Stokes correction, and put \(w=U-h\). The inputs are an \(L^\infty_tL^2_x\cap L^2_tH^1_x\) bound for \(w\) on \(B_{3/4}\times I\) and an \(L^3\) bound for \(h\) there. These are inputs from the bounded-cubic-scale argument, not conclusions about every singular cylinder.

Choose \(0\le\chi\le1\) smooth, supported in \(B_{3/4}\), equal to one on \(B_{1/2}\). Extend \(v=\chi w\) by zero. Write \(A=\|v\|_{L^\infty_tL^2_x}\) and \(D=\|\nabla v\|_{L^2_{t,x}}\) on \(I\). The cutoff cost is included:
\[
D^2\le 2\int_{I\times B_{3/4}}\chi^2|\nabla w|^2
       +2\int_{I\times B_{3/4}}|\nabla\chi|^2|w|^2.
\]
No divergence-free condition or evolution equation for \(v\) is used.

**High frequencies.** Let \(S_\lambda\) have a smooth multiplier \(m(\xi/\lambda)\), with \(0\le m\le1\), equal to one on \(B_1\) and zero outside \(B_2\). Put \(g=(1-S_K)v\) and \(d(t)=\|\nabla v(t)\|_2\). Plancherel gives \(\|g(t)\|_2\le\min(A,K^{-1}d(t))\) and \(\|\nabla g(t)\|_2\le d(t)\). Spatial Hölder interpolation and the homogeneous Sobolev inequality therefore give
\[
\|g(t)\|_3^3
 \le \|g(t)\|_2\,\|g(t)\|_2^{1/2}\,\|g(t)\|_6^{3/2}
 \le A K^{-1/2} C_S^{3/2} d(t)^2.
\]
Integrating and taking a cube root yields \(\|g\|_{L^3(I\times\mathbb R^3)}\le T K^{-1/6}\), with \(T=C_S^{1/2}A^{1/3}D^{2/3}\).

**Low frequencies and harmonic correction.** Let \(b=|B_1|\) and \(k_1\) be the convolution kernel of \(S_1\). Cauchy–Schwarz gives \(\|S_1v(t)\|_\infty\le\|k_1\|_2 A\). Since \(|Q_\theta|=b\theta^5\),
\[
N_\theta(S_1v)\le L\theta,\qquad L=b^{1/3}\|k_1\|_2 A .
\]
For \(x\in B_{1/2}\), the harmonic mean-value formula on \(B_{1/4}(x)\) and Hölder give \(|h(x,t)|\le |B_{1/4}|^{-1/3}\|h(t)\|_{L^3(B_{3/4})}\). Thus \(H=b^{1/3}\|h\|_{L^3(I;L^\infty(B_{1/2}))}\) is bounded by the input. Integrating over \(B_\theta\) and bounding the time integral by its value on \(I\) gives \(N_\theta(h)\le H\theta^{1/3}\). This does not assume a uniform-in-time bound for \(h\).

**Extraction.** Given \(\delta>0\), choose the radius first:
\[
s=\min\!\left(\tfrac12,\frac{\delta}{4(1+H+L)}\right),\qquad \theta=s^3 .
\]
Then \(H\theta^{1/3}+L\theta\le\delta/4\). Next choose \(k\ge1\) with \(T2^{-k}\le\delta s^2/4\), and set \(J=6k,\ K=2^J\). This gives \(N_\theta(g)\le\theta^{-2/3}TK^{-1/6}\le\delta/4\). On \(Q_\theta\), where \(\chi=1\), the exact telescoping identity is
\[
U=h+S_1v+g+\sum_{j=0}^{J-1}B_jv,\qquad B_j=S_{2^{j+1}}-S_{2^j}.
\]
If \(N_\theta(U)\ge\delta\), the triangle inequality forces \(\sum_j N_\theta(B_jv)\ge\delta/2\). Consequently some \(j<J\) satisfies
\[
\boxed{\quad \theta^{-2}\int_{Q_\theta}|B_jv|^3
          \ \ge\ \bigl(\delta/(2J)\bigr)^3 .\quad}
\]
In original variables the observation cylinder is \(Q_{r\theta}(x_0,t_0)\), not a cylinder with a newly selected center. The frequency interval is \([2^j/r,2^{j+2}/r]\) for the **localized, corrected** velocity.

This last qualification matters. For the band kernel \(\kappa_j(z)=2^{3j}\kappa(2^jz)\), the difference \(B_j(\chi w)-\chi B_jw\) has integrand \(\kappa_j(x-y)(\chi(y)-\chi(x))w(y)\). Taking absolute values, using the Lipschitz bound, and applying Young gives
\[
\|[B_j,\chi]w\|_3
 \le 2^{-j}\|\nabla\chi\|_\infty
       \big\||z|\kappa(z)\big\|_1\|w\|_3
\]
for the zero extension of \(w\). The extraction does not discard this error: it measures \(B_j(\chi w)\) directly. It does not prove that replacing that band by one of the uncut velocity preserves the lower bound.

**Why the argument stops.** Energy bounds alone cannot select the bounded-cubic scale. For example, take nonzero solenoidal \(\phi\in C_c^\infty(B_1;\mathbb R^3)\) and \(a(x,t)=(-t)^{-5/8}\phi(x/\sqrt{-t})\) on \(-1<t<0\). Changing spatial variables gives \(\|a(t)\|_2^2=(-t)^{1/4}\|\phi\|_2^2\) and \(\|\nabla a(t)\|_2^2=(-t)^{-3/4}\|\nabla\phi\|_2^2\), so both energy-class bounds hold. But for \(0<r\le1\) the support stays inside \(B_r\) throughout \((-r^2,0)\), giving exactly
\[
r^{-2}\int_{Q_r}|a|^3
 =r^{-2}\|\phi\|_3^3\int_0^{r^2}s^{-3/8}\,ds
 =\tfrac85\|\phi\|_3^3r^{-3/4}.
\]
This is not an NS counterexample. It identifies the missing step: localization fixes the center of the shell test, but obtaining its input scale or excluding its output requires an evolution estimate.

**Lean status.** The exact Lean proof texts with no declaration-level errors are in Turn 4 (`cylinder_shell_extract`), Turn 5 (`cylinder_shell_parameters`, `cylinder_high_cubic_slice`, `cylinder_high_cubic_energy`), Turn 6 (`cylinder_cutoff_gradient`, `cylinder_ball_volume`), and Turn 7 (`cylinder_envelope_cubic`, `cylinder_kernel_commutator`, `cylinder_slice_interpolation`). These cover the extraction, parameter choice, and component estimates, not the full Fourier/Stokes argument. No submitted file compiled cleanly: the supplied prefix failed at `eLpNorm_mono_ae hmajor`, where the replayed Mathlib expects a measurability argument first. There is no axiom-audited proof of either requested theorem.
