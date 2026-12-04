REPORT:

Neither `answer_P` nor `answer_notP` is proved. The pressure-packet construction does establish an analytic result about the canonical local smooth solution: at a **fixed initial velocity jet**, both the Riccati ratio \(\mathcal R=h_t/h^2\) and its time derivative can be made arbitrarily large and positive. But the same family remains smooth through the deadline predicted by its initial ratio, and by that deadline \(\mathcal R\) has fallen below half its initial value.

**Exact packet calculation.** Write \(N(x)=1/(4\pi|x|)\), \(q=|x|^2/2\), \(Jx=e_1\times x\), and take the compact solenoidal packet \(b(x)=g(q)Jx\), with \(g\) smooth, nonnegative and nonzero on some interval of positive \(q\). Put
\[
m=\int x_1^2g(q)^2\,dx,\qquad \mu=\int x_1^2g(q)\,dx.
\]
Both are positive. Choose radial primitives vanishing at infinity with \(\rho''=g^2\) and \(\chi=-\rho'\), where primes denote derivatives in \(q\). Then
\[
bb^\top=J\big(D_x^2\rho+\chi I\big)J^\top,\qquad
\operatorname{div}\operatorname{div}(bb^\top)=(\Delta-\partial_{11})\chi.
\]
The Hessian term disappears under double divergence by antisymmetry of \(J\). Integrating \(\partial_1(x_1\chi)\) gives \(\int\chi=m\). Newton's shell theorem therefore gives the **exact** exterior pressure \(p_b=-m\partial_{11}N\).

Place two identical packets at separation \(\ell d\), where \(d=(0,1,1)/\sqrt2\) and \(\ell\) exceeds twice their support radius. At either center, the companion's pressure Hessian \(H\) satisfies
\[
\frac{4\pi\ell^5}{m}H=
\begin{pmatrix}-9&0&0\\0&9/2&15/2\\0&15/2&9/2\end{pmatrix}.
\]
The companion's contribution to the Euler time derivative of the integrated stress \(\int bb^\top\) of one packet is exactly \(-\mu(JH+(JH)^\top)\). Indeed, for harmonic \(\phi\) on the packet ball,
\[
\int x_k g(q)\phi(y+x)\,dx=\mu\,\partial_k\phi(y).
\]
This follows by integrating by parts with a compact radial primitive of \(-g\) and applying the harmonic mean-value property to \(\partial_k\phi\). Apply it to each component of the companion's pressure gradient. The isolated packet's own integrated stress derivative is zero: it is symmetric and invariant under rotations about \(e_1\), its \(11\) entry vanishes since \(b_1=0\), and its trace vanishes by the Euler energy identity.

Reverse the spin of both packets. Their integrated stress and its Euler time derivative are consequently
\[
mM_0,\qquad \frac{\mu m}{4\pi\ell^5}M_1,\qquad
M_0=\operatorname{diag}(0,2,2),\quad M_1=\operatorname{diag}(0,-30,30).
\]
Spin reversal preserves the quadratic stress and reverses its cubic time derivative.

**Transfer to the stagnation point.** Rotate the pair by \(Q\) about \(e_2\), translating its midpoint to \(Rn\). Let \(K(n)_{ij}=4\pi\partial_{zzij}N(n)\) for unit \(n\). At \(n=e_z\), \(K=\operatorname{diag}(-12,-12,24)\), giving the two contractions
\[
K:QM_0Q^\top=24(1-3\sin^2\theta),\qquad
K:QM_1Q^\top=1080\cos^2\theta.
\]
On \(0\le\tan(\theta/2)\le1/2\), the first changes sign and the second stays strictly positive. These strict inequalities survive moving the observation direction off-axis. For the specific unit vector \(n=(40,80,1999)/2001\), exact rational computation gave first-contraction endpoint values \(>20\) and \(<-15\), respectively, and second contraction \(>300\) throughout.

Add all symmetry copies of the rotated pair, transforming velocity as a vector. This \(n\) has trivial stabilizer, so distinct pair midpoints separate proportionally to \(R\). Every copy contributes the same contraction since the symmetries preserve \(e_z\) up to sign. Across each pair the observation kernel is \(K(n)/(4\pi R^5)+O(R^{-6})\) in its corresponding frame. The stress and its isolated-pair Euler derivative have bounded \(L^1\) norms uniformly in the rotation. Other pairs alter the acceleration on its support by only \(O(R^{-4})\), by the exterior pressure formula. Thus both leading signs survive for sufficiently large **fixed** \(R\), uniformly over the rotation interval.

Take \(A=\operatorname{diag}(1/2,1/2,-1)\) and the solenoidal core
\[
c=\nabla\times\big(\eta(x)((Ax)\times x)/3\big)
\]
with a compact radial cutoff equal to one near zero. It equals \(Ax\) there. Write \(u_0=c+L b_\theta\), where \(b_\theta\) is the symmetrized remote field, disjoint from the core. These are admissible smooth compact data with zero force. On the local strong branch, symmetry fixes a stagnation point at the origin. For \(h(t)=-\partial_z u_z(0,t)\), one has \(h(0)=1\) and
\[
h'(0)=a+L^2\beta(\theta),\qquad
h''(0)=L^3\gamma(\theta)+O(L^2).
\]
In the first identity there is no mixed pressure source because the supports are disjoint. In the second, the projected evolution differentiated once has degree at most three in the initial amplitude. Its cubic term is the pure-packet Euler term. Since the remote field vanishes on a neighborhood of zero, its differentiated local convection contributes nothing there: the cubic coefficient is precisely the observation kernel applied to the Euler stress derivative computed above. The lower-order coefficients are bounded uniformly in \(\theta\).

It follows that \(\beta\) is continuous with opposite endpoint signs and \(\gamma\ge d_*>0\) on the interval. Fix \(k>0\) with \(2k^2<d_*\). For every sufficiently large \(L\), tune the angle by the intermediate value theorem so that \(h'(0)=kL^{3/2}\). Then
\[
\mathcal R(0)=kL^{3/2},\qquad
\mathcal R'(0)=h''(0)-2h'(0)^2
 \ge (d_*-2k^2)L^3-O(L^2).
\]
Tuning matters: amplifying a *fixed* shape with \(\beta>0\) instead gives \(\mathcal R'(0)=-2\beta^2L^4+O(L^3)\).

**Why even the improving ratio fails its deadline test.** Set \(T=1/h'(0)\), the blow-up time predicted by keeping \(\mathcal R=\mathcal R(0)\), and \(w(\sigma)=h(T\sigma)\). The needed Taylor error is controlled on the actual local solution, not just at \(t=0\). Indeed, \(U(x,s)=u(x,s/L)/L\) has uniformly bounded initial \(H^{10}\) norm and viscosity \(\nu/L\). The Sobolev energy estimate \(d\|U\|_{H^{10}}/ds\le C\|U\|_{H^{10}}^2\), dropping the nonpositive viscous term, gives a common smooth interval \(0\le s\le s_0\). Differentiating the projected equation bounds \(\partial_s^jU\) in \(H^{10-2j}\) there for \(j\le3\). Since \(H^4(\mathbb R^3)\) controls a pointwise first derivative, \(|h'''|\le CL^4\) up to \(s_0/L\), which exceeds \(T\) for large \(L\).

Thus \(w(0)=w'(0)=1\), \(r=w''(0)>2\), and \(\sup_{[0,1]}|w'''|=O(L^{-1/2})\le1\). Taylor's inequality keeps \(w,w'>0\) and gives
\[
w(1)\ge 2+r/2-1/6,\qquad w'(1)\le1+r+1/2.
\]
Consequently
\[
w(1)^2-2w'(1)\ge(r/2-1/6)^2+1/3>0,\qquad
\frac{\mathcal R(T)}{\mathcal R(0)}=\frac{w'(1)}{w(1)^2}<\tfrac12.
\]
In fact the ratio falls to \(O(1)\) by time \(\varepsilon/L\) for sufficiently small fixed \(\varepsilon>0\): the bound on \(h'''\) keeps \(h''\ge d_*L^3/4\) that long, giving \(h(\varepsilon/L)\gtrsim L\), while \(h'(\varepsilon/L)=O(L^2)\).

The two Lean submissions reported no errors in the new scalar declarations `pressure_packet_jet_selection` and `pressure_packet_ratio_mean`, but neither whole submission compiled: the supplied library failed earlier at `eLpNorm_mono_ae hmajor` because the pinned signature expected a measurability argument first. The packet and lifespan results above are analytic, not Lean-verified. They rule out inferring persistence **at the scale of the initial ratio** from these favorable jets. They neither establish nor exclude a smaller positive lower bound persisting to its own deadline, and they provide no breakdown or comparison argument excluding every `NSGlobalSol`.
