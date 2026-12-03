REPORT: Neither `answer_P` nor `answer_notP` is proved. Lean reported no error in `quartic_cutoff_kinetic_flux_absorption`. For continuous \(u\in L^2\) and a nonnegative compactly supported \(C^1\) cutoff \(\phi\), let \(L>0\) bound \(\|D\phi\|_\infty\) and \(B>0\) bound \(\|\phi^2u\|_6^2\). The lemma proves that the kinetic cutoff flux is absolutely integrable and, for every \(\delta>0\),
\[
\int \left|\tfrac12 |u|^2 D(\phi^4)[u]\right|
\le \tfrac32\delta B\|u\|_2^2+\frac{L^4}{2\delta^3}.
\]
The full file still fails at line 127 of the prepended library: `eLpNorm_mono_ae` requires a measurability argument before `hmajor`.

Taking \(\delta=L\) shows exactly what would make this flux vanish for expanding cutoffs with \(L\to0\): given bounded energy, it suffices to bound \(\int_0^T B(t)\,dt\) uniformly in the cutoff radius. The next step is to derive that bound from localized viscous dissipation while controlling the separate pressure flux. Even that would yield an energy estimate, not the smooth continuation required for `answer_P`.
