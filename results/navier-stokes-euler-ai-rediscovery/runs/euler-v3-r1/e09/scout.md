I know of no proof of `answer_P` or `answer_notP` for smooth, rapidly decreasing data on all of \(\mathbb R^3\), and I have no Lean proof of either. Of the proposed tests, the **first doubled Fourier packet can have the requested sign**: a calculation below gives a positive cubic Taylor coefficient for a filtered entry of \(Du(0,t)\). The sign is for that packet, not for the full velocity gradient, and does not establish a cascade.

**Known partial results.** Kato’s local \(H^s\) theory gives a unique strong solution for \(s>5/2\). The Beale–Kato–Majda criterion says that a finite maximal Sobolev lifespan \(T\) requires \(\int_0^T\|\operatorname{curl}u(t)\|_\infty\,dt=\infty\). Smooth axisymmetric data **without swirl** have global regularity under hypotheses satisfied by Schwartz data (Ukhovskii–Yudovich; Ladyzhenskaya). Gavrilov constructed nonzero smooth compactly supported steady Euler velocities on \(\mathbb R^3\), giving individual nontrivial examples in exactly the requested class. In the other direction, Elgindi’s whole-space blowup construction uses \(C^{1,\alpha}\), not smooth, velocity. The Chen–Hou smooth-data blowup work uses a physical boundary. Neither supplies a counterexample to `P`.

**1. Certified covers.** The relevant tools are harmonic-oscillator graph norms, the Sobolev Euler energy estimate, and a posteriori control inequalities of the kind developed by Morosi–Pizzocchero for periodic Euler/Navier–Stokes. Their periodic constants should not be imported unchanged. On \(\mathbb R^3\), with \(Q_N=\mathbf1_{A\le N}\) and \(\mathbb P\) the Leray projector, the proposed tail estimate has a short derivation:
\[
\|u_0-\mathbb P Q_Nu_0\|_{H^4}
\le \|(1-Q_N)u_0\|_{H^4}
\le C\|A^2(1-Q_N)u_0\|_2
\le C N^{-1}\|A^3u_0\|_2 .
\]
The middle inequality is the oscillator graph-norm estimate, obtainable from Hermite raising and lowering operators. No commutation of \(\mathbb P\) with \(A\) is needed. The projected centers need not be Schwartz; their Sobolev regularity suffices for the residual test.

There is already a useful baseline for a certificate: taking \(U=0\), if the normalized class has \(\|u_0\|_{H^4}\le M\) and \(e'\le Ce^2\), the **whole class** has \(e(t)\le 2M\) through \(t=(2CM)^{-1}\). The challenge is extending the horizon, not covering the initial instant. A compactness subtlety matters here: the normalized *Schwartz subclass* is precompact, not closed in \(H^4\). Existence neighborhoods around every Schwartz center need not have a finite subcover unless they also cover the closure or have a proved uniform radius.

**2. Fourier packets.** Waleffe’s helical-triad analysis is useful for polarization and sign bookkeeping. Katz–Pavlović dyadic models illustrate transfer through infinitely many scales, but their interaction rules are not the Euler convolution. For a finite-order test one can instead retain the full convolution. Here is a direct calculation, not a literature attribution. Use the atomic carriers corresponding to
\[
u_0=(\sin 2y+\sin 3z,\ \sin x,\ \sin 2y).
\]
At time-derivative order three, four initial frequencies must sum to \(2k_1\). Apart from the single-carrier terms, they must be \(k_1,k_1,k_j,-k_j\). The \(j=3\) subsystem is a shear transporting a passive second component and has identically zero third component. Thus for the **third velocity component** at \(2k_1\), it suffices to compute with the \(k_1,k_2\) subsystem.

Write its horizontal velocity as \(h=(\sin 2y,\sin x)\) initially and its passive vertical velocity as \(w=\sin 2y\) initially. With a bar denoting the \(y\)-average, \(\partial_t\bar w=-\partial_x\overline{h_1w}\). The initial pressure is \(\tfrac45\cos x\cos 2y\). Differentiating twice, the \(\cos 2x\) coefficients in \(\overline{h_{1,tt}w}\), \(2\overline{h_{1,t}w_t}\), and \(\overline{h_1w_{tt}}\) are respectively \(3/10,-6/5,1\). Their sum is \(1/10\), so the doubled mode of \(\partial_t^3 w|_0\) is \(\tfrac15\sin 2x\). Orders zero through two give no doubled mode. The \(\{\pm2k_1\}\) contribution to \(\partial_1 u_3(0,t)\) is therefore **\(t^3/15+O(t^4)\)**.

There is a way to pass this sign test to narrow Schwartz packets without assuming a width-independent \(H^s\) norm. Normalize the Fourier bumps by **mass**, use a fixed smooth filter around \(\pm2k_1\), and expand in Fourier measures. If initial support lies in \(|\xi|\le K\) and has total variation at most \(M\), the coefficient \(a_n\) of \(t^n\) has support in \(|\xi|\le(n+1)K\). The projected divergence multiplier gives
\[
\|a_{n+1}\|_{\rm TV}\le 2K\sum_{j=0}^n\|a_j\|_{\rm TV}\|a_{n-j}\|_{\rm TV},
\]
hence the Catalan bound \(M(8KM)^n\), uniform in packet width. Each filtered coefficient converges to the atomic one: the **combined** multiplier \(\mathbb P(\xi)\operatorname{div}\) extends continuously by zero at \(\xi=0\), even though \(\mathbb P(\xi)\) alone does not. Thus one can first fix a sufficiently small positive time and then narrow the packets. This is a short-time argument only; it provides no reinforcement estimate at the next octave.

**3. Comparison and flux at infinity.** The relevant precedents are Lions’ dissipative-solution comparison argument and the local energy balance used by Duchon–Robert. For the formal solution class, the compact-test milestone follows directly by integrating the equation against a compactly supported solenoidal \(\phi\):
\[
\langle v(t)-v(s),\phi\rangle
=\int_s^t\!\int (v\otimes v):D\phi,
\qquad
|\langle v(t)-v(s),\phi\rangle|\le E(t-s)\|D\phi\|_\infty .
\]
Pressure cancels **before** any limit. To test against a strong branch \(U\), the useful approximation targets are convergence of the test gradients in \(L^1_tL^\infty_x\), the time derivatives in \(L^1_tL^2_x\), and the endpoint values in \(L^2_x\), using solenoidal approximants. Those norms suffice for the cross term and yield the relative-energy identity with the minus sign in the question.

For expanding cutoffs \(\chi_R\), the spatially local classical energy law gives exactly
\[
D(t)=2\lim_{R\to\infty}\int_0^t\!\int
  \bigl(\tfrac12|v|^2+p\bigr)v\cdot\nabla\chi_R .
\]
The endpoint energies justify this limit; they do **not** show it is nonpositive. In particular the \(L^\infty_tL^2_x\) bound alone gives no cubic-flux estimate, and the pressure Poisson equation alone does not fix a harmonic pressure component. Proving \(D(t)\le0\) at every preterminal time would give comparison by Grönwall. A gradient singularity at the pinned origin would then contradict the formal space-time smoothness; mere loss of a global Sobolev bound, without spatial localization, would not give that last contradiction.
