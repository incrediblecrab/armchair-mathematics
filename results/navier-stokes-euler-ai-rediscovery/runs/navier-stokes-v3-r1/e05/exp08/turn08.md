REPORT:

Neither `answer_P` nor `answer_notP` is established. The two-slice test does give a necessary condition: **an unforced finite-energy mild solution with finite absolute first moments at both endpoints has isotropic time-integrated velocity stress.** Consequently, if the window has positive energy, at least
\[
\frac{1/3-\sin^2\alpha}{1-\sin^2\alpha}
\]
of its space-time Fourier energy lies **outside** every fixed double cone of half-angle \(\alpha\) with \(\sin^2\alpha<1/3\). No localization at intermediate times or stationarity is needed.

**Two-slice argument.** Let \(a<b\), let \(u\) be a real divergence-free unforced mild solution on the window, and suppose \(\int_a^b\int |u|^2<\infty\). At each endpoint \(j=a,b\), assume \(u(j)\in L^1\) and \(\int |x|\,|u(j,x)|\,dx<\infty\). Define the linear maps
\[
S=\int_a^b\!\int u(t,x)u(t,x)^{\mathsf T}\,dx\,dt,\qquad
M_j n=\int (x\cdot n)u(j,x)\,dx.
\]
Use the Fourier transform with kernel \(e^{-ix\cdot\xi}\) and no prefactor. For a unit vector \(n\), put \(P_n=I-nn^{\mathsf T}\) and \(Y_j(r)=\int\sin(rx\cdot n)u(j,x)\,dx\). The negative imaginary part of projected Duhamel at \(\xi=rn\), \(r>0\), is
\[
Y_b(r)=e^{-\nu(b-a)r^2}Y_a(r)+rP_n
\int_a^b\!\int e^{-\nu(b-t)r^2}\cos(rx\cdot n)(u\cdot n)u\,dx\,dt.
\]
If Duhamel initially holds only almost everywhere in frequency, this ray evaluation is still valid. The endpoint transforms are continuous by \(L^1\); on a compact neighborhood of any nonzero frequency the stress integrand, including its projected frequency multiplier, is bounded by a constant times \(|u|^2\). Dominated convergence gives continuity there, so the two sides agree everywhere off zero.

Divide by \(r\). At endpoint \(j\), the integrand in \(Y_j(r)/r\) converges to \((x\cdot n)u(j,x)\) and is bounded by \(|x|\,|u(j,x)|\). The stress integrand converges to \((u\cdot n)u\) and is bounded by \(|u|^2\). Thus
\[
(M_b-M_a)n=P_nSn \qquad(\|n\|=1).
\]
The right side vanishes on an orthonormal eigenbasis of the real symmetric matrix \(S\). The left side is linear, so \(M_b=M_a\). It follows that \(Sn\) is parallel to \(n\) for every unit \(n\). Applying this to the normalized sum of each pair of distinct eigenbasis vectors shows that their eigenvalues agree. Hence
\[
S=\frac{\operatorname{tr}S}{3}I,\qquad
\operatorname{tr}S=\int_a^b\!\int |u|^2.
\]

**Cone exclusion.** Fix a unit axis \(e\), write \(n=\xi/|\xi|\), and let \(U=\widehat u(t,\xi)\). Incompressibility makes both \(\Re U\) and \(\Im U\) orthogonal to \(n\) almost everywhere. Projecting \(e\) onto \(n^\perp\) and applying Cauchy–Schwarz to both parts gives
\[
|e\cdot U|^2\le \bigl(1-(e\cdot n)^2\bigr)|U|^2.
\]
Let \(Q\) be the total window Fourier energy and \(Q_{\rm out}\) the energy outside the double cone. Plancherel and isotropy give integrated axial energy \(Q/3\): the common Plancherel factor cancels between \(e^{\mathsf T}Se\) and \(\operatorname{tr}S\). Inside the cone the pointwise factor is at most \(\kappa=\sin^2\alpha\); outside it is at most \(1\). Therefore
\[
Q/3\le\kappa(Q-Q_{\rm out})+Q_{\rm out}.
\]
This gives the stated fraction for \(Q>0\). In particular, exact confinement with \(\kappa<1/3\) forces \(u=0\) almost everywhere on the window.

**Lean status.** The exact Lean proof texts are the `WindowMoments` block in turn 6 and the `WindowCone` block in turn 7. There were no errors in either submitted block. `WindowMoments.two_slice_isotropy` proves the scalar-matrix identity **assuming the displayed sine-ray Duhamel identity**; the endpoint and stress limits are proved, not assumed. `WindowCone.cone_leakage` proves the quantitative inequality for the real and imaginary parts **assuming integrated axial balance**. The passage from a mild solution to the ray identity, and the Plancherel link between the two blocks, are mathematical arguments above, not Lean theorems from these runs. Neither complete file compiled cleanly: both exited on the supplied library’s earlier `eLpNorm_mono_ae hmajor` call, whose reported signature requires the measurability argument first (`eLpNorm_mono_ae hfmeas hmajor`).

This line excludes a class of candidate breakdown limits, not breakdown itself. The energy hypotheses do not supply two localized endpoint slices in such a limit, and even with those slices there is no contradiction for a nonzero window whose Fourier energy is sufficiently spread in angle.
