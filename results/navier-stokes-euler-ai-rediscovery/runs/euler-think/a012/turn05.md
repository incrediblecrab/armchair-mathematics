REPORT: Neither `answer_P` nor `answer_notP` was proved. `EulerJacobi.material_line_pressure_jacobi` compiled without `sorry`. For an `EulerGlobalSol`, let \(x'=v(x,t)\), \(A(t)=D_xv(x(t),t)\), and \(H(t)=D_x^2p(x(t),t)\). If a material line satisfies \(q'=Aq\) on a positive-time interval, then \((Aq)'=-Hq\) there. This is an identity, not a bound on stretching.

The local vorticity-form transport proof did not compile: Lean interpreted `ω` as the regularity index `⊤`, not the intended bilinear form. The immediate repair is to rename it `vortForm` and recompile, then identify transported vorticity on a **local** classical branch, without assuming global existence.

The analytic gap is to bound \(\int_0^T\|\operatorname{curl}v(t)\|_\infty\,dt\) at any putative finite maximal time \(T\). One sufficient target from the projected-envelope lemma is to prove, uniformly over vorticity paths for some \(0<\beta<1\), that at each running maximum \(c\) of \((T-t)^\beta\|q(t)\|\),
\[
\langle q(c),-H(s)q(s)\rangle
\le \frac{\beta(\beta+1)}{(T-s)^2}\|q(c)\|\,\|q(s)\|
\qquad(0<s<c).
\]
This would give an integrable vorticity envelope. No such pressure estimate was established.
