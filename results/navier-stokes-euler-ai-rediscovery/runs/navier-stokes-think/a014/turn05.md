REPORT: Neither `answer_P` nor `answer_notP` is proved. Lean reported no error in `late_enstrophy_decay_of_energy_and_enstrophy_inequalities`. For an admissible force, write \(F(t)=\|f(\cdot,t)\|_2\). If \(0\le E\le L\), \(Z\ge0\), \(E'+\nu Z\le2F\sqrt E\), and \(Z'\le cZ^3+kF^2\), then there is an \(M>0\), independent of the solution and its interval of existence, such that
\[
Z(T)\le\frac{M}{T-cM^2/2}\qquad(T>cM^2/2).
\]
This excludes enstrophy blowup **after** the threshold for solutions satisfying those hypotheses; it does not establish survival **to** the threshold.

The early-time gap is real for these scalar inequalities. When \(Z_0\ge1/\sqrt{2cT}\) and \(L>\nu\sqrt{2T/c}\), the profile \(Z(t)=1/\sqrt{2c(T-t)}+(Z_0-1/\sqrt{2cT})e^{-Rt}\) blows up at \(T\) while satisfying \(Z'\le cZ^3\) and, for sufficiently large \(R\), \(E(t)=L-\nu\int_0^t Z(s)\,ds>0\). This is an analytic example, not a Navier–Stokes counterexample. Its Lean proof remains unverified: line 282 needs `add_le_add (le_refl H)` in place of `add_le_add_left … H`. The full file also fails at library line 127, where the call needs `eLpNorm_mono_ae hfmeas hmajor`.

The next target for `P` is a PDE estimate the scalar profile need not satisfy: show that before any candidate early breakdown time \(T\), some sequence \(t_n\uparrow T\) has bounded \(\|v(\cdot,t_n)\|_3\). That would allow endpoint continuation; the late enstrophy estimate does not supply it.
