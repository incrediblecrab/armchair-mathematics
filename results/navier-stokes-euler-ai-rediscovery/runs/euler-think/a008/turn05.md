REPORT: Neither `answer_P` nor `answer_notP` was proved. `material_chord_pressure_bound` compiled without `sorry`. For \(0\le t\le T\), let \(q'=u\), \(u'=a\), and \(B'(s)=(T-s)K(s)\) with \(K\ge0\). Under the lemma’s continuity hypotheses, if
\[
\langle q(c),a(s)\rangle\le \|q(c)\|K(s)\|q(s)\|
\qquad(0<s<c\le t),
\]
then
\[
\|q(t)\|\le(\|q(0)\|+t\|u(0)\|)\exp(B(t)-B(0)).
\]
Only the acceleration component toward the later chord needs control; no regularity at a deadline \(T>t\) is required. The sharper power-law estimate in turn 4 did not compile and is not claimed.

The next step toward `answer_P` is to apply the compiled lemma to vorticity \(q\) along a classical particle path, using \(D_t^2\omega=-(\nabla^2p)\omega\). The missing estimate is a projected pressure bound of the displayed form, uniform over particle paths for each fixed admissible datum, with \(\exp(B(t)-B(0))\) integrable up to a putative finite maximal time \(T\). Since admissibility bounds both initial vorticity and its initial material derivative, that estimate would give the time-integrated vorticity bound needed for smooth continuation. No such pressure bound was established.
