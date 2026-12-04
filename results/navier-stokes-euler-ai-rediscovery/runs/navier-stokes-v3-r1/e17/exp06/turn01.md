REPORT:

The first mixed \(x_1x_2\) stress moment vanishes **at every phase** for a compactly supported exact linearized Euler wave. For a finite-energy wave, a nonzero moment forces a specific \(r^{-4}\) oscillation in the exterior radial velocity. This gives a screening test, but proves neither `answer_P` nor `answer_notP`.

Let \(U\) be the smooth compact axisymmetric core, \(W(\tau)\) the wave, \(h(y)=y_1y_2\), and \(H=D^2h\). With \(S=U\otimes W+W\otimes U\), the mixed coefficient is
\[
Q(\tau)=\int S:H=2\int(U_1W_2+U_2W_1).
\]
Only azimuthal frequency \(2\) of the cylindrical components of \(W\) contributes: the integrand before the factor \(2\) is the imaginary part of \(e^{2i\theta}(U_r+iU_\theta)(W_r+iW_\theta)\).

**An instantaneous test for an exact wave.** Suppose \(\partial_\tau W+\operatorname{div}S=-\nabla\pi\) and \(\operatorname{div}W=0\). Define
\[
\Psi=\tfrac13(y_1y_3,-y_2y_3,y_2^2-y_1^2),\qquad
J(\tau)=\int\eta\,\Psi\cdot\operatorname{curl}W(\tau),
\]
where \(\eta\) is a smooth compact cutoff equal to one near \(\operatorname{supp}U\). Direct differentiation gives \(\operatorname{curl}\Psi=\nabla h\). Taking the curl of the wave equation and integrating by parts gives
\[
J'=-\int\operatorname{curl}(\operatorname{div}S)\cdot\eta\Psi
   =-\int\operatorname{div}S\cdot\nabla h
   =Q.
\]
The cutoff derivatives drop out because \(S\) is supported on the core. Thus a periodic wave automatically has *mean* \(Q=0\), but the instantaneous test is whether \(J\) is constant.

In fact the oscillation of \(J\) can be read off exactly outside the core. Take \(R>R_0\) with the core inside \(B_{R_0}\), put \(Y(\omega)=\omega_1\omega_2\), and define the unnormalized sphere projections
\[
b(R,\tau)=\int_{S^2}Y\,\pi(R\omega,\tau)\,d\omega,\qquad
d(R,\tau)=\int_{S^2}Y\,\omega\cdot W(R\omega,\tau)\,d\omega .
\]
Since \(-\Delta\pi=\partial_i\partial_j S_{ij}\), Green's identity with \(h\) gives
\[
Q=2R^3b-R^4\partial_R b,\qquad b=a(\tau)R^2+\frac{Q(\tau)}{5R^3}.
\]
Outside the core, \(\partial_\tau d=-\partial_R b\). Integrate between any two phases. If \(W\) is spatially \(L^2\) at both, the difference of the two \(d\)'s belongs to \(L^2((R_0,\infty),R^2\,dR)\) by Cauchy–Schwarz on the sphere. Hence the term \(-2R\int_{\tau_0}^{\tau_1}a\) must vanish, leaving
\[
d(R,\tau_1)-d(R,\tau_0)=\frac{3}{5R^4}\bigl(J(\tau_1)-J(\tau_0)\bigr).
\]
No pressure decay assumption was needed. Since \(|Y|\le 1/2\), multiplying by \(R^3\) and integrating yields
\[
\int_{R_0<|y|<L}|y|\,|W(\tau_1)-W(\tau_0)|\,dy
\;\ge\; \frac65\,|J(\tau_1)-J(\tau_0)|\log(L/R_0).
\]
Consequently even a noncompact finite-energy wave with finite absolute first spatial moment at every phase has \(Q\equiv0\).

**Consequence for annular gluing.** For an unforced candidate, set \(M_\chi=\int\chi(u\otimes u):H\). Testing the pressure equation gives
\[
M_\chi=-\int p\,\Delta(\chi h)
       -\int(u\otimes u):[D^2(\chi h)-\chi H].
\]
Both multipliers are supported in the cutoff annulus, and \(\int\Delta(\chi h)=0\). Thus \(C^1\) annular data up to \(T\), with pressure taken modulo a time-dependent constant, give a \(C^1\) extension of \(M_\chi\).

Write \(\lambda=(T-t)^{-1/2}\), \(c=\lambda^\gamma\). For the profile \(u=\lambda[cU+\sqrt c\,W(\tau)+e_t](\lambda x)\), suppose \(\sup_\tau\|W\|_2<\infty\) and \(\|e_t\|_{L^2(\lambda\operatorname{supp}\chi)}=o(\sqrt c)\). The pure core moment vanishes by axisymmetry, since \(\chi=1\) on the shrinking core. Changing variables, the wave-square term is \(O(\lambda^{-1}c)\), and all terms involving \(e_t\) are \(o(\lambda^{-1}c^{3/2})\) by Cauchy–Schwarz. Hence
\[
M_\chi=(T-t)^\alpha[Q(\tau(t))+o(1)],\qquad
\alpha=\tfrac12-\tfrac34\gamma .
\]
For \(0<\gamma<2/3\), one has \(0<\alpha<1\). A \(C^1\) extension would have terminal value zero and thus be \(O(T-t)\). If the continuous fast time tends to infinity, taking times at any fixed phase of a periodic wave forces \(Q=0\) at that phase. The argument is unchanged after subtracting a \(C^1\) background moment; it does not differentiate the remainder.

This line is therefore **exhausted at mixed order for compact exact waves**. It can reject a less localized wave with nonconstant \(J\), provided the stress remainder is controlled across the cutoff region, not merely on the rescaled core. Neither a wave passing the test nor exclusion of one failing it decides global Navier–Stokes regularity.
