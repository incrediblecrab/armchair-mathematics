REPORT:

A nonzero limiting torque density forces **one fixed harmonic to be resonant on an entire interval**. For the smooth periodic linearized Euler wave in the swirl-core trial, let \(\lambda=2\pi/T\) be its time frequency, \(\omega(a)>0\) the meridional orbit frequency on \(L=a\), and \(\Omega(a)\) the mean azimuthal drift there. There must be integers \(n,k,j\), with \(k\ne0\) and \(|j|=1\), and an \(\epsilon>0\) such that
\[
n\lambda=k\Omega(a)+j\omega(a)\qquad(M-\epsilon<a<M).
\]
This is an exclusion test for trial cores, not a proof of `answer_P` or `answer_notP`.

**Selecting the harmonic.** Write \(\ell_V=rV_\theta\) and \(b(V)=\langle V\cdot\nabla\ell_V\rangle_{s,\theta}\), averaging in time and azimuth. On a compact tube around the maximizing ring with \(0<r\le R\), let \(W_N\) truncate the Fourier series of the cylindrical components of \(W\) to \(|n|,|k|\le N\). Since \(\ell_V=(-x_2,x_1,0)\cdot V\), bilinearity gives
\[
\|b(W)-b(W_N)\|_\infty
\le (1+R)(\|W\|_{C_x^1}+\|W_N\|_{C_x^1})\|W-W_N\|_{C_x^1},
\]
with norms uniform in time. The right side tends to zero: integration by parts in \(s,\theta\) gives arbitrarily fast Fourier decay also for the first meridional derivatives, and an azimuthal derivative costs only one power of \(|k|\).

Write \(W_h\) for the complex mode with phase \(k\theta-n\lambda s\), where \(h=(n,k)\). Orthogonality gives \(b(W_N)=\sum_h b_h\) over the retained modes, with
\[
b_h=\big\langle\operatorname{Re}(\overline{W_h}\cdot\nabla\ell_{W_h})\big\rangle_{s,\theta}.
\]
The high superlevels shrink to the unique maximizing ring, so the limiting ratio \(J(a)/|\{L>a\}|\), for \(J(a)=-\int_{L>a}b(W)\,dx\), equals minus the ring value of \(b(W)\). If it is nonzero, a finite truncation already has nonzero ring value. Fix one of its harmonics with \(b_h(*)\ne0\), where \(*\) denotes the ring. For \(J_h(a)=-\int_{L>a}b_h\,dx\) and \(d\mu_a=dS/|\nabla L|\), coarea gives on the nearby regular levels
\[
\left|\frac{J_h'(a)}{\mu_a(\{L=a\})}-b_h(*)\right|
\le \sup_{L=a}|b_h-b_h(*)|\longrightarrow0.
\]
Thus \(J_h'\) has a strict fixed sign throughout a one-sided interval. This step does not require a bound on \(1/|\nabla L|\) at the ring.

**Cancellation on a detuned band.** Put \(D=\partial_s+U\cdot\nabla\) for the steady Euler core \(U\), \(W_h^a=W_h\cdot\nabla L\), and \(\ell_h=\ell_{W_h}\). The mode solves the homogeneous linearized Euler equation with pressure \(q_h\). Its angular momentum equation is
\[
D\ell_h+W_h^a=-ikq_h.
\]
Indeed, dot the velocity equation with the axial rotation generator: the two terms differentiating that generator cancel because its derivative is skew-symmetric. If \(k=0\), then \(\operatorname{Re}(\overline{W_h^a}\ell_h)=-D|\ell_h|^2/2\). For every real bump \(F(a)\) in the interval, integration by parts using \(\operatorname{div}W_h=0\) gives
\[
\int F(L)b_h=-\int F'(L)\operatorname{Re}(\overline{W_h^a}\ell_h)=0.
\]
Here and below integrals include the time average; integrals of \(D\)-derivatives vanish by periodicity, incompressibility and \(DL=0\). By coarea the left side is \(\int F(a)J_h'(a)\,da\), so the selected harmonic has \(k\ne0\).

Use the ring condition from the research log for this harmonic:
\((n\lambda-k\Omega_*)^2=\det A>0\), where \(A\) is the meridional velocity Jacobian. In meridional Morse coordinates \(L=M-|y|^2/2\), the meridional flow is tangent to circles. Its linearization is therefore skew-symmetric, with angular speed \(\sqrt{\det A}\). Orienting the angle positively, its angular speed is \(\sqrt{\det A}+O(|y|)\) uniformly on each circle. Hence \(\omega(a)\to\sqrt{\det A}>0\), and \(\Omega(a)\to\Omega_*\) since the instantaneous azimuthal drift is continuous.

Suppose a near-maximal level \(a_0\) were detuned for the selected harmonic: \(d_j(a_0)=j\omega(a_0)+k\Omega(a_0)-n\lambda\ne0\) for every integer \(j\). There is then an open band about \(a_0\) with all these divisors bounded away from zero: the large-\(|j|\) bound follows from \(\omega\) being bounded below, leaving finitely many divisors to check by continuity. Take the meridional angle \(\phi\) proportional to travel time and straighten azimuth by subtracting a periodic primitive in \(\phi\) of \((U_\theta/r-\Omega)/\omega\). In the resulting coordinates \((a,\phi,\eta)\), \(U=\omega\partial_\phi+\Omega\partial_\eta\).

On this band solve \(\partial_s\xi+[U,\xi]=W_h\) in the same time–azimuthal harmonic. On meridional mode \(j\), the coordinate equations are
\[
id_j\xi_j^a=W_j^a,\qquad
id_j\xi_j^\phi=W_j^\phi+\omega'\xi_j^a,\qquad
id_j\xi_j^\eta=W_j^\eta+\Omega'\xi_j^a .
\]
These include the squared-divisor shear terms. Rapid meridional Fourier decay gives a smooth inverse on compact subbands. Taking divergence gives \(D\operatorname{div}\xi=0\); the scalar operator has no kernel in this harmonic on the band, so \(\operatorname{div}\xi=0\).

In Cartesian components \(W_h=D\xi-(\xi\cdot\nabla)U\). Substituting into \(DW_h+(W_h\cdot\nabla)U=-\nabla q_h\) and using \((U\cdot\nabla)U=-\nabla p_U\) gives
\[
D^2\xi+(\nabla^2p_U)\xi=-\nabla q_h.
\]
Test against \(F(L)\bar\xi\) for a real bump supported in the band. The \(D^2\) term integrates to \(-\int F|D\xi|^2\), and the pressure Hessian is real symmetric. The imaginary part of the right side must therefore vanish. Spatial integration by parts using \(\operatorname{div}\xi=0\) yields
\[
\operatorname{Im}\int F'(L)q_h\overline{\xi^a}=0.
\]
Now \(D\xi^a=W_h^a\). Integrating by parts in \(D\) and using the angular momentum equation gives
\[
\int F'\operatorname{Re}(\overline{W_h^a}\ell_h)
=\int F'\operatorname{Re}\big(\overline{\xi^a}W_h^a+ik\overline{\xi^a}q_h\big)=0.
\]
The first term vanishes as a \(D\)-derivative and the second by the imaginary-part identity. Thus \(\int F(a)J_h'(a)\,da=0\) for every bump in the band. This contradicts the strict sign proved above. The cancellation needed here is of \(J_h'\); it does not assume the flux \(J_h\) itself vanishes on an isolated detuned band.

**No index switching.** Every sufficiently near-maximal regular level is consequently resonant for the *same* \(n,k\). The continuous function \((n\lambda-k\Omega(a))/\omega(a)\) is integer-valued throughout a connected interval, hence equals one integer \(j\). Taking the ring limit in the squared-frequency condition gives \(j^2=1\).

The identity can be checked directly from meridional orbit integrals: if \(T_m(a)\) is the return time and \(d\tau\) is travel time, it requires
\[
n\lambda T_m(a)-ka\oint_{L=a} r^{-2}\,d\tau=2\pi j
\]
throughout that interval, since \(U_\theta/r=a/r^2\) there. Failure arbitrarily close to \(M\) for every fixed triple excludes the trial even for an infinite smooth Fourier spectrum. If the identity holds, the displacement operator has a kernel on the whole interval; the cancellation proof stops there. I did not exclude such cores or construct a Navier–Stokes counterexample.
