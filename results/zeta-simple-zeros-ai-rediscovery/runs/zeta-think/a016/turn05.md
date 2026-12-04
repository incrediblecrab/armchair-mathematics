REPORT: No explicit \(\kappa>0\) was proved. The strongest unconditional Lean bound established here remains \(\kappa=0\), with no claim of optimality.

Two `sorry`-free lemmas compiled. `PassingCenters.mollified_zeta_passing_center` proves that if \(F\) is real \(C^2\), \(M\) is differentiable, and \(|F(u)|=\|M(u)\|^2|\zeta(1/2+iu)|\), then the tests
\[
2|F(t)|\le h|F'(t)|,\qquad
4h\int_{t-h}^{t+h}|F''(v)|^2\,dv<|F'(t)|^2
\]
certify a **simple** critical-line zero with ordinate in \([t-h,t+h]\subset(0,T]\), for \(h>0\). No nonvanishing assumption on \(M\) is needed: the squared mollifier cannot create a simple zero.

`PassingCenters.weighted_passing_measure` gives a quantitative next target. Take \(W(t)=\min\{B,|F'(t)|^2\}\) where the first test passes and \(W(t)=0\) elsewhere, with \(B>0\). If \(G\) is the set of centers in \((a,b]\) passing both tests, the lemma gives
\[
B|G|\ \ge\ \int_a^b W(t)\,dt-8h^2\int_{a-h}^{b+h}|F''(v)|^2\,dv.
\]
The missing numerator estimate is to exhibit a mollified \(F\) and prove that this difference is at least \(pBT\) for an explicit \(p>0\), uniformly for large \(T\), on interior windows with \(0<h\le1/\log T\). That would certify at least \(pT\) measure of passing centers. Together with a still-unproved Lean estimate \(N(T)\le CT\log T\) for explicit \(C>0\), the verified covering lemma would then give \(\kappa=p/(2C)\).
