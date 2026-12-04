REPORT: I derived the finite-cutoff optimality system, including strict positivity of the terminal multiplier, and a cutoff-independent lower bound on the forcing cost. The bound stays finite as the target radius tends to infinity. The adjoint also gives a quantitative obstruction: if bounded-cost paths reach arbitrarily large radii, then a specific adjoint amplification ratio must diverge along intermediate-radius minimizers. I did not rule this out or prove either Lean theorem.

**Attainment and optimality.** Work on the normalized \(2\pi\)-periodic three-torus. Let \(V_N\) be the real divergence-free Fourier space with \(|k|\le N\), and \(\Pi_N\) its orthogonal projection. Write
\[
 A=-\nu\Delta,\qquad B(a,b)=\Pi_N((a\cdot\nabla)b),\qquad F(u)=Au+B(u,u).
\]
Fix \(\nu,H,r>0\). For \(u\in H^1([0,H];V_N)\) with \(u(0)=0\), put \(g=\dot u+F(u)\) and \(J(u)=\frac12\int_0^H\|g\|_2^2\,dt\). Denote the infimum of \(\sqrt{2J(u)}\) under \(\|u(H)\|_4=r\) by \(m_N(r)\).

A linear ramp to any vector of norm \(r\) is feasible. Since \(\langle B(u,u),u\rangle=0\) and \(A\ge0\), the energy inequality gives
\[
 \sup_t\|u(t)\|_2\le\int_0^H\|g(t)\|_2\,dt\le\sqrt{2HJ(u)}.
\]
Thus a minimizing sequence is uniformly bounded in \(V_N\), and \(F(u)\) is uniformly bounded there for **fixed** \(N\). The equation \(\dot u=g-F(u)\) bounds the sequence in \(H^1\). A subsequence converges uniformly and weakly in \(H^1\); its controls converge weakly in \(L^2\) because \(F(u)\) converges uniformly. The endpoint constraint passes to the limit, and weak lower semicontinuity gives attainment.

Use the endpoint functional \(\Phi(w)=\|w\|_4^4/4\). Path scaling gives \(D\Phi(u(H))[u(H)]=r^4\ne0\). Hence for some \(\lambda\in\mathbb R\), every variation \(h\) with \(h(0)=0\) satisfies
\[
 \int_0^H\langle g,\dot h+DF(u)h\rangle\,dt
   =\lambda\langle\Pi_N(|u(H)|^2u(H)),h(H)\rangle .
\]
Interior variations first give \(\dot g=DF(u)^*g\) distributionally. The right side is \(L^2\), so \(g\in H^1\); the coupled finite-dimensional equations then bootstrap to smoothness. Integration by parts in space and time gives precisely
\[
 -g_t-\nu\Delta g+
 \Pi_N\!\left[(\nabla u)^Tg-(u\cdot\nabla)g\right]=0,\qquad
 g(H)=\lambda\Pi_N(|u(H)|^2u(H)).
\]

In fact \(g(t)\ne0\) at every time: a zero would imply \(g\equiv0\) by uniqueness for the homogeneous adjoint ODE, and then \(u\equiv0\). The minimizer first reaches radius \(r\) at \(H\); otherwise prepend a zero waiting interval to the path stopped at its first hit, strictly decreasing cost. The Hamiltonian
\[
 K=\tfrac12\|g\|_2^2-\langle g,F(u)\rangle
\]
is constant, since its derivative is \(\langle\dot g,\dot u\rangle-\langle g,DF(u)\dot u\rangle=0\). Thus \(K=\|g(0)\|_2^2/2>0\). At the endpoint,
\[
 \lambda(\Phi\circ u)'(H)=\langle g(H),\dot u(H)\rangle
 =K+\tfrac12\|g(H)\|_2^2>0.
\]
The first-hit property makes the left derivative of \(\Phi\circ u\) nonnegative, proving \(\lambda>0\).

**An exact value-function identity.** Equip the terminal covector with the dual norm \(\|\ell\|_*=\sup_{w\in V_N,\ \|w\|_4\le1}|\langle\ell,w\rangle|\). Hölder gives \(\|g(H)\|_*=\lambda r^3\), with equality witnessed by \(w=u(H)/r\); this needs no uniform \(L^4\) bound for \(\Pi_N\).

Stopping a minimizer for a larger radius at a smaller radius and prepending zero waiting time shows that \(m_N\) is strictly increasing. At every differentiability radius, \(s\mapsto J((s/r)u)\) touches \(m_N(s)^2/2\) from above at \(r\). Their derivatives agree there, and stationarity along the scaling variation gives
\[
 \boxed{\displaystyle
 m_N'(r)=\frac{\lambda r^3}{m_N(r)}
        =\frac{\|g(H)\|_*}{\|g\|_{L^2_tL^2_x}}.}
\]
This holds for **every** minimizer at such a radius, without assuming uniqueness.

**Cutoff-independent estimate.** For \(h\in L^2([0,H];V_N)\), solve \(\dot z+DF(u)z=h,\ z(0)=0\). Adjoint duality gives \(\int_0^H\langle g,h\rangle=\langle g(H),z(H)\rangle\). With \(S(\tau)=e^{\nu\tau\Delta}\), the two estimates needed for Duhamel’s formula are
\[
 \|S(\tau)\Pi_N h\|_4\le C(1+(\nu\tau)^{-3/8})\|h\|_2,\qquad
 \|S(\tau)\Pi_N\operatorname{div}T\|_4\le C(\nu\tau)^{-7/8}\|T\|_2 .
\]
Indeed, separate the constant mode and use \(\|y\|_4\le C\|y\|_2^{1/4}\|\nabla y\|_2^{3/4}\) on mean-zero fields. Each Fourier derivative of the heat multiplier costs at most \(C_j(\nu\tau)^{-j/2}\) on \(L^2\), and the divergence term has zero mean. All constants are independent of \(N\).

The first-hit property gives \(\|u(t)\|_4\le r\). The linearized convection is the projected divergence of \(u\otimes z+z\otimes u\), whose tensor has \(L^2\) norm at most \(2r\|z\|_4\). Thus, writing \(Z(t)=\|z(t)\|_4\), Duhamel and Cauchy–Schwarz give
\[
 Z(t)\le L_H\|h\|_{L^2_tL^2_x}
       +d\int_0^t(t-s)^{-7/8}Z(s)\,ds,\qquad
 L_H=C_0(\sqrt H+\nu^{-3/8}H^{1/8}),\quad d=C_1\nu^{-7/8}r.
\]
Take the supremum after multiplying by \(e^{-\beta t}\), with \(\beta=(2d\Gamma(1/8))^8\). The weighted convolution kernel has \(L^1(0,\infty)\) norm \(1/2\), including the factor \(d\). Consequently \(Z(H)\le2L_H e^{\beta H}\|h\|_{L^2_tL^2_x}\). Using \(h=g\) in the duality identity and then the boxed formula gives
\[
 m_N'(r)\ge (2L_H)^{-1}\exp(-C H r^8/\nu^7)
 \quad\text{for almost every }r>0.
\]
Since increments of a monotone function dominate the integral of its almost-everywhere derivative and \(m_N(0)=0\), this proves
\[
 \boxed{\displaystyle
 \min_{\|u(H)\|_4=R}J(u)\ \ge\
 \frac1{8L_H^2}\left(\int_0^R e^{-C H s^8/\nu^7}\,ds\right)^2 .}
\]
This is uniform in \(N\), but its right side does **not** diverge with \(R\).

**What remains.** Suppose \(R_j\to\infty\) and \(m_{N_j}(R_j)\le M\) at fixed \(\nu,H\). On \([\sqrt{R_j},R_j]\) the integral of \(m_{N_j}'\) is at most \(M\), whereas the integral of \(dr/r\) is \(\frac12\log R_j\). Hence for each sufficiently large \(j\) there is a differentiability radius \(r_j\) in that interval where every minimizer satisfies
\[
 \frac{\|g\|_{L^2_tL^2_x}}{r_j\|g(H)\|_*}
 =\frac1{r_jm_{N_j}'(r_j)}
 \ \ge\ \frac{\log R_j}{2M}.
\]
Thus a bound on this ratio depending only on \(\nu,H,M\) for bounded-cost minimizers at \(r\ge1\) would suffice for uniform coercivity. The heat estimate gives exponential rather than linear growth of the unnormalized amplification, so it cannot supply that bound. The variational reduction identifies an optimizer-specific target, but the large-radius estimate and the formal whole-space question remain open here.
