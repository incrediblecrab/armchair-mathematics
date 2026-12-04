REPORT:

**The localized obstruction holds.** For the proposed periodic-wave balance, a finite-mode wave cannot supply the required flux if its nonaxisymmetric harmonics are all detuned on even one open band sufficiently close to a unique nondegenerate maximum circle. In fact, a candidate wave must have a nonaxisymmetric harmonic that is *exactly resonant throughout an open interval* of levels. This is an analytic exclusion, not a Lean proof of `answer_P` or `answer_notP`.

**Sign of the required flux.** Write \(M=\max L>0\), let \(r_*>0\) be the radius of the maximizing circle, and let \(H=-D^2_{r,z}L\) at its meridional point. Assume \(H\) is positive definite. For the compact core, all levels sufficiently close to \(M\) from below are regular tori. Write \(\Sigma_a=\{L=a\}\) and \(V(a)=|\{L>a\}|\). The divergence theorem gives
\[
\int_{\Sigma_a}|\nabla L|\,dS=-\int_{L>a}\Delta L\,dy.
\]
Differentiating this and the volume terms in the proposed \(J\) by coarea gives
\[
-J'(a)=\int_{\Sigma_a}\frac{-\nu\Delta L+\gamma a/2}{|\nabla L|}\,dS-\frac32 V(a).
\]
In meridional Morse coordinates \(q\), one has \(L=M-|q|^2/2\) and \(\left|\det\partial(r,z)/\partial q\right|_{q=0}=1/\sqrt{\det H}\). Since \(dy=r\,dr\,dz\,d\theta\) and \(dq=d(|q|^2/2)\,d\phi\), the coarea density of any continuous axisymmetric weight \(h\) tends to \(4\pi^2r_* h_*/\sqrt{\det H}\). Also \(V(a)\to0\) and \(\Delta L=-\operatorname{tr}H\) on the circle, since \(L_r=0\) there. Thus
\[
\boxed{\displaystyle
\lim_{a\uparrow M}-J'(a)=
\frac{4\pi^2r_*}{\sqrt{\det H}}
\left(\nu\operatorname{tr}H+\frac{\gamma M}{2}\right)>0
}
\]
for the proposed \(\nu,\gamma>0\). In particular \(J'<0\) on a whole interval, not just along a sequence.

**Displacement on a band.** Use \(a=L\), a meridional angle \(\phi\) normalized by the volume density, and azimuth \(\theta\), so \(dy=\rho(a)\,da\,d\phi\,d\theta\). Such a \(\phi\) is obtained by integrating the positive density around each meridian and normalizing its period to \(2\pi\). Since \(U(L)=0\), axisymmetry and incompressibility give \(U=u(a)\partial_\phi+b(a,\phi)\partial_\theta\).

In fact \(u(a)\ne0\) on these regular positive tori. To see this, write the physical meridional velocity as \(u(L)Q\), with \(Q(L)=0\) denoting tangency. Its meridional self-advection is \(u(L)^2(Q\cdot\nabla)Q\), whose first derivatives vanish on any torus where \(u(a)=0\). Taking the meridional curl of steady Euler there leaves only the centrifugal term, hence \(\partial_z(L^2/r^3)=0\). This would give \(L_z=0\) everywhere on a closed regular meridian, impossible at its highest \(z\)-point, where its normal is vertical. Subtracting from \(\theta\) a periodic primitive in \(\phi\) of \((b-\bar b)/u\) now gives volume-preserving straight angles \(\vartheta\) with \(U=\omega(a)\cdot\partial_\vartheta\).

For a time-periodic wave of period \(T\), put \(d=i(2\pi n/T+k\cdot\omega(a))\) on harmonic \((n,k)\). In the coordinate frame the exact inverse of \(\partial_\tau\xi+[U,\xi]=W\), wherever \(d\ne0\), is
\[
\xi^a=W^a/d,\qquad
\xi^\vartheta=W^\vartheta/d+\omega'(a)W^a/d^2.
\]
The second term is necessary: it cancels the shear term \(-\xi^a\omega'\) in the bracket. For finitely many detuned modes this gives a smooth periodic displacement on the open band. It is solenoidal: taking divergence gives \((\partial_\tau+U\cdot\nabla)\operatorname{div}\xi=0\), and the density \(\rho(a)\) ensures that divergence introduces no new harmonics. Each of its coefficients is therefore annihilated by a nonzero \(d\).

**Why local inversion suffices, including for nonaxisymmetric pressure.** Take \(F\in C_c^\infty(I)\) on the detuned interval. All integrals below are over the band; weights \(F(L)\) and \(F'(L)\) vanish near its boundary. Put \(Z=\partial_\theta\), \(m=Z\cdot W\), \(s=\xi(L)\), and \(D=\partial_\tau+\mathcal L_U\). The displacement and linearized angular-momentum equations give \(Ds=W(L)\) and \(Dm=-W(L)-Zp\), respectively. Hence, abbreviating the weights by \(F,F'\),
\[
I_F:=\int F'mW(L)
=\frac d{d\tau}\int F'(ms+s^2/2)+\int F's\,Zp .
\]
Set \(\eta=[Z,\xi]\), \(w=W^\flat\), and \(\beta=dU^\flat\). Since \(Zs=\eta(L)\) and \(\eta\) is solenoidal, integration by parts gives \(\int F's\,Zp=\int F\,dp(\eta)\). The linearized Euler equation in one-form notation is \(Dw+\iota_W\beta=-dp\). Moreover \(D\eta=[Z,W]\) and \(D\beta=0\) by steady Euler. Rotation invariance gives
\[
\int Fw([Z,W])=\tfrac12\int F Z(|W|^2)=0,\qquad
\int F\beta(\xi,[Z,W])=\int F\beta(W,\eta),
\]
the latter by integrating \(Z(\beta(\xi,W))\). Substituting these identities gives
\[
\int F\,dp(\eta)
=-\frac d{d\tau}\int F\bigl(w(\eta)+\tfrac12\beta(\xi,\eta)\bigr).
\]
Thus \(I_F\) is a periodic time derivative and has zero mean. No displacement outside the band was used. The axisymmetric part of the wave need not be inverted: for that part \(Zp=0\), so \(F'mW(L)=-D(F'm^2/2)\), and its cross terms with nonaxisymmetric modes integrate to zero in azimuth.

The required flux gives the opposite result. Its pairing is \(\langle I_F\rangle=\int_I F'(a)J(a)\,da\): coarea gives the viscous term, while integrating the volume terms in \(a\) gives \(\frac12\int[\gamma L F(L)-3\int_{-\infty}^{L}F(b)\,db]\,dy\). Choosing any nonnegative, nonzero bump \(F\) in the band yields \(-\int_I FJ'>0\), a contradiction.

Consequently the zero sets of the finitely many nonaxisymmetric divisors must cover the near-maximum interval: a point outside their union would have a detuned neighborhood. These sets are closed, so at least one contains an open subinterval. This rules out isolated resonances as a way to supply the flux. It does **not** rule out an interval-persistent resonance or show that an arbitrary Navier–Stokes breakdown must have the proposed wave form; neither direction of `Problem.P` follows.
