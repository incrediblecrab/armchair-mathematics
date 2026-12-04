REPORT:

Neither `answer_P` nor `answer_notP` is proved. I found a failure of the proposed cumulative estimate **on an actual smooth Euler evolution, before the first doubling and while \(J'>0\)**. This occurs even for a common monotone cutoff of strain and swirl. With more general exterior shells, the failure can occur with the initial axial strain, axial vorticity, favorable pressure Hessian, and energy all fixed.

**Monotone cutoff.** Write \(\rho=\log |x|\), \(m=z/|x|\), and \(D=d/d\rho\). Use the streamfunction \(r^2 z f(\rho)/2\) and swirl velocity \(r g(\rho)\), where \(r\) is cylindrical radius. Let \(a=f(-\infty)>0\), \(b=g(-\infty)\), and \(H(t)=p_{zz}(0,t)\). The pressure Poisson formula, with \(q=\operatorname{tr}((Du)^2)\), is
\[
H=-q(0)/3+\operatorname{PV}\int_{\mathbb R^3}
             \frac{3m^2-1}{4\pi |x|^3}q(x)\,dx .
\]
At time zero the local term is \(-a^2/2+2b^2/3\); the shell integral in turn 1 is \(-a^2/7-4b^2/15\). Thus
\[
H(0)=-9a^2/14+2b^2/5 .
\]

Take \(f=a\phi(\rho/L)\), \(g=b\phi(\rho/L)\), where \(\phi\) is smooth, nonincreasing, one before \(0\), and zero after \(1\). At \(b^2=45a^2/28\), one has \(H(0)=0\), but
\[
H'(0)=134a^3/49+O(L^{-1})>0
\]
for sufficiently large finite \(L\). The error estimate in turn 3 uses the degree-four meridional acceleration coefficient \(F\): substituting \(F_{\rm app}=-30fDf/49\) into its equation leaves a residual of size \(O(L^{-2})\) supported on an interval of length \(L\). The inverse of \((D-2)(D+7)\) has kernel of \(L^1\) norm \(1/14\), so \(\|F-F_{\rm app}\|_1=O(L^{-1})\). Its pairing weight \(2f+16Df/15+2D^2f/15\) is uniformly bounded. This justifies taking the computed limit of the pressure derivative.

Fix such an \(L\) and denote the critical datum's \(H'(0)\) by \(\kappa>0\). Now **lower** \(b^2\) by \(5\delta/2\), so that \(H_\delta(0)=-\delta<0\). These compact smooth data have a common short classical lifespan, and \(H'_\delta(s)\to\kappa\) as \((\delta,s)\to(0,0)\). Indeed, local Euler continuous dependence in \(H^{10}\), the projected velocity equation, and the pressure Riesz transforms give continuity of the time derivative of the pressure Hessian at the origin. Since \(J''=-H_\delta J\),
\[
J_\delta'(t)=a+\delta t-\tfrac12(\kappa+o(1))t^2 .
\]
At \(t_\delta=3\delta/\kappa\) this gives
\[
J_\delta'(t_\delta)^2-a^2
   =-3a\delta^2/\kappa+o(\delta^2)<0 .
\]
Throughout this prefix \(J_\delta'>0\), and \(1<J_\delta(t_\delta)<2\). Hence the exact work \(-2\int_0^{t_\delta}H_\delta JJ'\,ds\) is **negative**, whereas \(c(J_\delta(t_\delta)^4-1)>0\) for every \(c>0\). This is not merely an unfavorable instantaneous derivative: the initially favorable pressure fails the integrated test on the same branch.

**Fixed-jet exterior test.** A stronger variant avoids tuning \(H(0)\) close to zero. First take annular \(f,g\in C_c^\infty(\mathbb R_\rho)\), so the seed velocity vanishes near the origin. For swirl profile \(\beta g\), its initial pressure derivative is exactly
\[
H'(0)=C(f)-\frac85\beta^2\int (Df)g^2\,d\rho ,
\]
where \(C(f)\) is the pure-meridional contribution. To obtain the coefficient:

1. The centrifugal acceleration before projection is \(r g^2 e_r\). Its solenoidal projection is a degree-two meridional field of the same streamfunction form, with profile \(F\) satisfying \((D+5)F=-2g^2\). Indeed its azimuthal curl divided by \(r\) is \(-mD(D+5)F/(2|x|)=2mgDg/|x|\), the curl of the centrifugal acceleration divided by \(r\). The regular decaying solution gives the projection by uniqueness of the solenoidal \(L^2\) field with that curl.
2. The angularly averaged velocity-kernel integrand for a degree-two meridional field is \(-16 fDf/35\) (turn 1). Its polarized derivative paired with \(F\) integrates to zero, being \(-16D(fF)/35\). There is no contact term because the seed vanishes near the origin.
3. Azimuthal transport gives the swirl-profile derivative \((f+m^2Df)g-fP_2(m)Dg\), where \(P_2=(3m^2-1)/2\). The swirl kernel pairing averages to \(48fgDg/35-32g^2Df/35\). Integrating by parts gives \(-8\int (Df)g^2/5\). Meridional–azimuthal kernel pairings vanish.

Choose \(g\ne0\) supported where \(Df<0\), and then \(\beta\) large enough that the seed has \(H'(0)=\kappa>0\). Reversing just its meridional velocity gives a second seed with \(H'(0)=-\kappa\), since \(C\) is cubic and the displayed mixed term is odd in \(f\).

Let \(B\) be a compact cutoff core with \(a=b=1\), supported strictly inside the seed annulus. For either seed \(U_\pm\), take physical initial data \(B+\varepsilon^{-1}U_\pm\). Both have \(J'(0)=1\), \(\omega_z(0,0)=2\), and \(H(0)=-17/70\). They even have identical initial swirl, energy density, and pressure: the supports are disjoint, and the mixed meridional–azimuthal convection is axisymmetric and azimuthal, hence has zero divergence.

To test a prefix rigorously, first evolve \(U_\pm+\varepsilon B\) in time \(s\), writing \(J_{\varepsilon,\pm}\) for its stretch. On a common local lifespan,
\[
J_{\varepsilon,\pm}'(0)=\varepsilon,\qquad
J_{\varepsilon,\pm}''(0)=17\varepsilon^2/70,\qquad
J_{\varepsilon,\pm}'''(s)\longrightarrow\mp\kappa
\quad\text{as }(\varepsilon,s)\to(0,0).
\]
The last limit follows from \(J'''=-H'J-HJ'\) and the same smooth continuous dependence. Euler amplitude–time scaling therefore gives, for the **physical** branches,
\[
J_{\rm phys,\pm}'(\varepsilon^{3/2}\sigma)
=\varepsilon^{-1}J_{\varepsilon,\pm}'(\sqrt\varepsilon\,\sigma)
=1\mp\kappa\sigma^2/2+o(1)
\]
uniformly for bounded \(\sigma\). At \(\sigma=1/\sqrt\kappa\) the two work integrals tend respectively to \(-3/4\) and \(5/4\). Both stretches are still \(1+O(\varepsilon^{3/2})\), with positive derivative on the entire prefix. If fixed unit initial energy is desired, the dilation \(u(x,t)\mapsto \lambda u(x/\lambda,t)\) multiplies energy by \(\lambda^5\) and leaves \(J(t)\) and \(H(t)\) unchanged.

Thus the initial core and energy do not suffice to absorb the exterior pressure work, even over an arbitrarily short pre-doubling prefix. The examples do **not** exclude a specially selected cutoff whose exterior evolves favorably through every doubling. I found no estimate proving that persistence and no resulting contradiction to global smoothness.
