REPORT:

Neither `Problem.answer_P` nor `Problem.answer_notP` is proved. I obtained the band-selection and nonvanishing estimates. I also found a limitation: **on a single shrinking window, every band meeting the Planchon threshold can lie arbitrarily far above the kinetic-energy scale, even for exact smooth stationary Euler flows of unit energy.** The examples use different initial data on successive windows; they do not establish escape at a first singular time of one solution.

**Band selection.** Consider a classical strong Euler branch with first singular time \(T\), vorticity \(\omega\), and conserved \(M=\|u(t)\|_2>0\). Use a real even annular Littlewood–Paley multiplier with kernel \(k_\lambda(z)=\lambda^3 k(\lambda z)\), \(\lambda\in 2^{\mathbb Z}\). By Planchon’s continuation criterion, for any fixed \(0<c<\varepsilon_*\), where \(\varepsilon_*\) is the criterion’s threshold, every sufficiently small \(\delta>0\) admits a \(\lambda\) with
\[
\int_{T-\delta}^T\|\Delta_\lambda\omega(t)\|_\infty\,dt\ge c.
\]

Define the three fixed vector kernels \(K_{i,b}(y)=\sum_a\epsilon_{iab}(\partial_a k)(-y)\). Moving the curl onto the kernel and changing variables \(z=x+y/\lambda\) gives the exact normalization
\[
 U(y)=\frac{u(x+y/\lambda,t)}{M\lambda^{3/2}},\qquad
 \|U\|_2=1,\qquad
 (\Delta_\lambda\omega)_i(x,t)=M\lambda^{5/2}\langle U,K_i\rangle_{L^2}.
\]
Thus, with \(C^2=\sum_i\|K_i\|_2^2\), the window integral is at most \(CM\delta\lambda^{5/2}\), so \(\lambda\ge(c/(CM\delta))^{2/5}\). There is a time in the window and a point \(x\) where \(|\Delta_\lambda\omega(x,t)|>c/(2\delta)\); otherwise the integral is at most \(c/2\). At that point some component satisfies
\[
 |\langle U,K_i\rangle|>\frac{c}{2\sqrt3\,M\delta\lambda^{5/2}}.
\]
Consequently, if \(\delta_n\downarrow0\) and \(M\delta_n\lambda_n^{5/2}\le B\), one can fix the component and its sign on a subsequence and extract \(U_n\rightharpoonup U_*\) in \(L^2\). Testing against that same \(K_i\) gives
\[
 \|U_*\|_2\ \ge\ \frac{c}{2\sqrt3\,B\|K_i\|_2}>0 .
\]

There is also a consequence for the **unscaled** branch. It has a weak terminal trace \(u_T\): for every smooth compactly supported solenoidal test \(\phi\), the Euler equation gives \(|\tfrac d{dt}\langle u,\phi\rangle|\le M^2\|\nabla\phi\|_\infty\), and density and the uniform \(L^2\) bound give the trace. The physical test \(\lambda_n^{3/2}K_i(\lambda_n(\cdot-x_n))\) has fixed norm and Fourier support in an annulus tending to infinity. Its pairing with \(u_T\) therefore tends to zero, uniformly in \(x_n\). Subtracting that pairing in the preceding bound gives
\[
 M^2-\|u_T\|_2^2
 =\lim_n\|u(t_n)-u_T\|_2^2
 \ \ge\ \frac{M^2c^2}{12B^2\|K_i\|_2^2}.
\]
In particular, **if the weak terminal trace retains all the energy, then every sequence of detected bands must escape**. I did not establish energy retention at a singular time.

**Projected-equation test.** Write \(L=S_{\le\eta}u\), \(H=u-L\), and \(\omega_\lambda=\Delta_\lambda\omega\). With \(DL\) acting by matrix multiplication, the exact equation is
\[
 (\partial_t+L\cdot\nabla)\omega_\lambda
 =DL\,\omega_\lambda+[L\cdot\nabla,\Delta_\lambda]\omega
   +[\Delta_\lambda,DL]\omega
   +\Delta_\lambda\big((\omega\cdot\nabla)H-(H\cdot\nabla)\omega\big).
\]
The first term contributes \(\omega_\lambda^\top\operatorname{sym}(DL)\,\omega_\lambda\) to the squared-amplitude equation; incompressibility does not give it a sign. For \(\eta=2^{-k}\lambda\), the energy estimate for its integrated coefficient is \(C'2^{-5k/2}M\delta\lambda^{5/2}\), not uniformly small in the escape regime for fixed \(k\). Lowering \(\eta\) to the kinetic-energy scale controls that coefficient but leaves the intermediate frequencies in \(H\).

The following exact family shows why a one-window exclusion cannot follow just from that equation and the energy bound. Use Gavrilov’s compactly supported smooth nonzero stationary Euler velocity \(W\), with pressure \(p_W\). Normalize \(\|W\|_2=1\) and, by dyadic rescaling, arrange \(h=\|\Delta_1\operatorname{curl}W\|_\infty>0\). Such a band exists because a nonzero solenoidal \(L^2\) field cannot also be curl-free. Set \(\Lambda=2^n\), \(\delta=\Lambda^{-1}\), \(A=2c/h\), and, for large \(n\), put
\[
 u_n(x)=b_nW(x)+A W(\Lambda(x-x_*)),\qquad
 b_n=\sqrt{1-A^2\Lambda^{-3}} .
\]
Choose \(x_*\) so the velocity supports are disjoint. The cross convection terms vanish identically, so this is stationary Euler with pressure \(b_n^2p_W(x)+A^2p_W(\Lambda(x-x_*))\). Disjointness gives \(\|u_n\|_2=1\) exactly. Each initial field is smooth, compactly supported and admissible.

Put \(D=\|k\|_1\|\operatorname{curl}W\|_\infty\). At frequency \(\Lambda\), scaling and the reverse triangle inequality give
\[
 \delta\|\Delta_\Lambda\operatorname{curl}u_n\|_\infty
 \ge Ah-D/\Lambda>c
\]
for large \(n\). Conversely, at **any** dyadic frequency \(\mu\), bound the background by \(D\) and apply Bernstein to the packet alone, whose \(L^2\) norm is \(A\Lambda^{-3/2}\). This yields
\[
 \delta\|\Delta_\mu\operatorname{curl}u_n\|_\infty
 \le D/\Lambda+CA(\mu/\Lambda)^{5/2}.
\]
Hence every detected \(\mu\) is at least \((c/(2CA))^{2/5}\Lambda\) for large \(n\), whereas the kinetic-energy scale is only \(\Lambda^{2/5}\). Moreover \(\|u_n\|_\infty\le(1+A)\|W\|_\infty\). At every detected scale and for **every** choice of centers, the normalized velocities tend uniformly to zero and, being bounded in \(L^2\), weakly to zero in \(L^2\).

**Remaining gap.** The example rules out a uniform one-window argument, not an estimate exploiting the time history of a single putatively singular branch. In the comparable-scale case the fixed curl test detects a linear weak profile, but it does not identify the nonlinear stress: for instance, adding \(n^{-1}\operatorname{curl}(0,0,a(y)\sin(ny_1))\), with \(a\) smooth and compactly supported, changes no weak velocity limit while adding \(\tfrac12a^2 e_2\otimes e_2\) to the distributional limit of the stress, by oscillatory averaging. Thus neither convergence to an Euler profile nor exclusion of frequency escape for a first singularity was obtained.
