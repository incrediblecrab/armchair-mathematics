REPORT:

Neither `answer_P` nor `answer_notP` is established. The Gaussian balance gives two results: **every nonzero time-periodic rescaled velocity requires strictly positive mean inward energy flux**, and **every complete rescaled velocity with bounded Gaussian energy and nonpositive flux is zero**. Radial tangency \(y\cdot V=0\) is a sufficient condition for the second result.

Let \(\nu>0\) and suppose
\[
\partial_\tau V+\tfrac12V+(V+y/2)\cdot\nabla V=\nu\Delta V-\nabla Q,
\qquad \nabla\cdot V=0.
\]
For explicit sufficient regularity, assume \(V,Q\) are smooth and \(V,\partial_\tau V,\nabla V,\nabla^2V,Q,\nabla Q\) have at most polynomial spatial growth, locally uniformly in time. Write \(\gamma=\exp(-|y|^2/(4\nu))\), \(e=|V|^2/2\), and set
\[
E=\int e\gamma,\qquad D=\int |\nabla V|^2\gamma,\qquad
F=-\frac1{2\nu}\int (Q+e)(y\cdot V)\gamma .
\]

**Balance.** Form the spatial current \(J=\gamma[\nu\nabla e-(Q+e)V]\). Using \(\nu\nabla\gamma=-y\gamma/2\) and \(\nabla\cdot V=0\) gives
\[
\nabla\cdot J
=\gamma\left[\nu\Delta e-V\cdot\nabla(Q+e)-\tfrac12 y\cdot\nabla e
       +\frac{Q+e}{2\nu}\,y\cdot V\right].
\]
Since \(\Delta e=V\cdot\Delta V+|\nabla V|^2\), the velocity equation dotted with \(V\) turns the first three terms in brackets into \(\partial_\tau e+e+\nu|\nabla V|^2\). The boundary integral of \(J\) on the radius-\(R\) sphere tends to zero: it is bounded by the sphere area times a polynomial in \(R\) times \(\exp(-R^2/(4\nu))\). The same Gaussian domination justifies differentiation of \(E\) under the integral. Hence
\[
E'+E+\nu D=F.
\]

**Periodic velocities.** If \(V\) has period \(T>0\), then for every \(a\),
\[
\frac1T\int_a^{a+T}F\,d\tau
=\frac1T\int_a^{a+T}(E+\nu D)\,d\tau.
\]
If \(V\) is nonzero somewhere, some time in this interval has \(V\ne0\) on a spatial ball, by periodicity and continuity. Since \(\gamma>0\), \(E\) is positive at that time and, by continuity, on a subinterval of positive length. Thus the right side is strictly positive. No periodicity choice for the pressure is needed.

**Radially tangent velocities.** If \(y\cdot V=0\) everywhere, then \(F=0\). More generally, if \(F\le0\), then \((e^\tau E)'=e^\tau(F-\nu D)\le0\). For any \(s<\tau\) this gives \(0\le E(\tau)\le e^{s-\tau}E(s)\). If the trajectory exists back to \(-\infty\) with \(E(s)\le M\), letting \(s\to-\infty\) gives \(E(\tau)=0\). Positivity of \(\gamma\) and continuity of \(V\) then give \(V(\cdot,\tau)=0\) pointwise.

**Lean status.** The exact helper texts are in turn 2 (`period_budget`, `positive_period_mean`, `ancient_zero_of_nonpositive_flux`) and turn 7 (`current_hasDerivAt`, `local_balance`, `integral_directional_zero`, `slice_budget`). Those declarations produced no errors of their own. No submission compiled cleanly: the supplied library failed at `eLpNorm_mono_ae hmajor`, whose reported signature requires `eLpNorm_mono_ae hfmeas hmajor`. The final `gaussian_energy_balance` proof also failed at the derivative of \(a\mapsto y+a\,\mathrm{axis}_i\): unrestricted `simpa` simplified the target differently from the pointwise sum in its proof. Restricting that step to `simpa only [one_smul, zero_add] using ...` was not tested. The end-to-end balance is therefore an analytic result here, not a claimed compiled theorem.

This is a necessary-condition screen, not a general obstruction. The flux has no established sign for a general rescaled trajectory, and nothing proved here forces a breakdown limit to be periodic or radially tangent.
