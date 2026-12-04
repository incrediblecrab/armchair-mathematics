REPORT:

Neither `Problem.answer_P` nor `Problem.answer_notP` is proved. The proposed moment balance and interval flux bound hold on the classical branch described below. The attempted inference from the moment to inward motion fails: there are admissible data with **the same swirl field, energy, and signed moments for every weight**, but with arbitrarily large equatorial compression of either sign at the same material endpoint.

**Balance and boundary terms.** Write \(U=u^r\), \(W=u^z\), and \(D_t=\partial_t+U\partial_r+W\partial_z\). For \(r>0\), the azimuthal Euler equation gives \(D_t\Gamma=0\). Taking \(\partial_z\) of the radial equation minus \(\partial_r\) of the vertical equation gives
\[
D_t\omega^\theta
=\partial_z\big((u^\theta)^2/r\big)-(U_r+W_z)\omega^\theta.
\]
Since \(U_r+W_z=-U/r\) and \(D_t r=U\), division by \(r\) gives \(D_tq=r^{-4}\partial_z(\Gamma^2)\). Thus, with \(J=rqf(\Gamma)\) and \(F(s)=\int_0^s2y f(y)\,dy\),
\[
\partial_tJ+\partial_r(UJ)+\partial_z\!\left(WJ-\frac{F(\Gamma)}{r^3}\right)=0.
\]

On a compact time strip of a classical branch with a smooth flow transporting compactly supported swirl, pick \(\epsilon>0\) so \(f=0\) on \([-\epsilon,\epsilon]\). Then \(F=0\) there too. The flow image, over the whole strip, of the compact initial set \(\{|\Gamma_0|\ge\epsilon\}\) is compact and disjoint from the axis: \(\Gamma\) is transported and equals zero on the axis. One fixed rectangle \([\alpha,\beta]\times[0,h]\), with \(\alpha>0\), therefore suffices in the upper half-plane. The side and top fluxes vanish, and \(W(r,0,t)=0\) by reflection symmetry. Smoothness bounds \(\partial_tJ\) on the rectangle, justifying differentiation under the integral. The bottom face is the only term left:
\[
M_f'(t)=-\Phi_f(t),\qquad
M_f(t)=\int_{r,z>0}qf(\Gamma)r\,dr\,dz,\qquad
\Phi_f(t)=\int_0^\infty\frac{F(\Gamma(r,0,t))}{r^3}\,dr .
\]
This also gives the time-integrated identity by the fundamental theorem of calculus. For \(f\ge0\), \(F(s)\ge0\) even for \(s<0\), because the integrand and the orientation both change sign. Hence \(M_f\) is nonincreasing.

If a transported equatorial interval has \(\Gamma\ge g>0\), its endpoints remain ordered while the classical flow exists. Since \(F\) is nondecreasing on \([0,\infty)\),
\[
-M_f'(t)\ \ge\ F(g)\int_{a(t)}^{b(t)}r^{-3}\,dr
=\frac{F(g)}2\big(a(t)^{-2}-b(t)^{-2}\big).
\]
No width assumption enters. In fact, writing \(k_\rho=-U(\rho,0,t)/\rho\), the derivative of the factor in parentheses is \(2k_a/a^2-2k_b/b^2\), not a quantity of predetermined sign.

**Admissible data exhibiting the obstruction.** Choose a nonnegative smooth annular bump \(G(r)\) with a flat maximum \(G_*>0\) and two regular crossings \(a<b\) of a level \(g>0\), with \(G'(a)>0>G'(b)\) and \(G\ge g\) between them. Fix the swirl
\[
u^\theta(r,z)=G(r)\eta(z)/r,
\]
where \(\eta\) is smooth, even, compactly supported, and one on \([-1,1]\). Choose a smooth \(H_0\le0\) of negative integral supported strictly inside the flat maximum.

For the vertical profile, take \(V(z)=\tfrac12(z^2\chi(z))'\), with \(\chi\) smooth, even, supported in \((-1,1)\), and one near zero. Then \(V\) is odd, \(V'(0)=1\), and \(\int_0^\infty V=0\). All three properties hold for \(V_d(z)=dV(z/d)\), \(0<d\le1\). Define a meridional velocity by
\[
P[H,S]=(U,W)=\big(-H(r)S'(z),\,L_H(r)S(z)\big),
\qquad L_H=H'+H/r .
\]
Take the meridional part of the datum to be \(P[H_0,V]+\sigma P[G',V_d]\). It is divergence-free since \(r^{-1}\partial_r(rU)=-L_H S'=-\partial_zW\). All profiles are supported away from the axis, so the resulting Cartesian velocity is smooth and compactly supported, with the required reflection symmetry. It is admissible: every derivative has compact support, so its norm times \((1+\lVert x\rVert)^K\) is bounded for every real \(K\).

For each packet, \(\omega^\theta=-H S''-L_H'S\). On its support \(\Gamma=G(r)\); the azimuthal velocity itself contributes no \(\omega^\theta\). Integrating the packet in \(z>0\) gives exactly \(H\), since \(\int S''=-1\) and \(\int S=0\). Consequently, for **every** continuous \(f\),
\[
M_f(0)=\int f(G)(H_0+\sigma G')\,dr
=f(G_*)\int H_0\,dr .
\]
Indeed \(f(G)G'\) is the derivative of a primitive of \(f\) composed with \(G\), and \(G\) has equal endpoint values outside its support. Thus the obstruction applies even with a strictly negative common moment when \(f(G_*)>0\).

Nevertheless \(U(r,0,0)=-H_0(r)-\sigma G'(r)\). At the two crossings the initial endpoint velocities are \(-\sigma G'(a)\) and \(-\sigma G'(b)\). Reversing \(\sigma\) reverses both the inner endpoint's compression and the change in relative width. Even the feedback on the **exact flux**, not just its lower bound, reverses. Equatorial transport and \(H_0G'=0\) give \(\Gamma_t(r,0,0)=\sigma(G')^2\), so
\[
\Phi_f'(0)=\sigma\int_0^\infty
\frac{2G(r)f(G(r))(G'(r))^2}{r^3}\,dr .
\]
The coefficient is strictly positive if \(f\ge0\) is positive on part of the rising flank. Hence \(M_f(0)\) and \(M_f'(0)\) can agree for all weights while \(M_f''(0)\) has opposite signs for such a weight.

Energy does not distinguish these data either. The two meridional packets have disjoint radial supports, and swirl is pointwise orthogonal to both. The variable packet's energy is exactly \(\sigma^2(dA+d^3B)\), where
\[
A=4\pi\int_0^\infty r(G')^2\,dr\int_0^\infty (V')^2\,dz>0,\qquad
B=4\pi\int_0^\infty rL_{G'}^2\,dr\int_0^\infty V^2\,dz\ge0 .
\]
These powers follow by substituting \(z=dy\) in the two squared velocity components. For every sufficiently large \(|\sigma|\), continuity in \(d\) gives \(0<d\le1\) making this energy exactly one. This changes neither the moments nor the equatorial velocities above.

**Lean record.** The exact compiled Lean proof texts are the blocks in turns **4, 7, 9, 14, 15, 17, and 19**. In particular, `SwirlMoment.local_balance` and `interval_flux` are in turn 4; `SwirlQuadrant.quadrant_balance`, including differentiation and all four boundary faces, is in turn 19. `SwirlDatum.packet_admissible` is in turn 14; its radial parametrization is \(K(r^2)=H(r)/r\). The column cancellation and flux-density derivative are in turn 15, and `SwirlThickness.fixed_signed_moments`, `column_energy`, and `normalize_energy` are in turn 17. These are conditional calculus lemmas and initial-data results; the assembly on a classical cylindrical Euler branch above is analytic, not a Lean theorem about every `EulerGlobalSol`.

The instantaneous Biot–Savart comparison from these moments, swirl, and energy alone is therefore false. The examples compare different data at the initial time. They neither force a first halving on one branch nor exclude compression caused by additional dynamical structure.
