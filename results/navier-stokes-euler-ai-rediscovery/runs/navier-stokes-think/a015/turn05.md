REPORT: Neither `answer_P` nor `answer_notP` is proved. Lean reported no errors in `stopped_force_jet_bound`: if an admissible force vanishes for \(t\ge T\), then for every \(m,k\in\mathbb N\) and \(K\in\mathbb R\) there is \(C\ge0\) such that
\[
(1+\|x\|)^K\|D^m f(x,t)\|\le C(T-t)^k
\qquad (x\in\mathbb R^3,\ 0\le t\le T).
\]
Here \(D^m\) is the full space-time derivative within the half-space. The proof shows that every derivative vanishes at \(T\), then iterates the mean-value bound along each fixed-\(x\) time segment. The full file did not compile: line 127 of the supplied library omits the measurability argument in `eLpNorm_mono_ae hfmeas hmajor`.

The next test for a proposed singular velocity \(v\) with force stopped at \(T\) is to compute the spatial curl of \(R=\partial_t v+(v\cdot\nabla)v-\nu\Delta v\). Since \(\nabla\times R=\nabla\times f\), a nonzero finite-order term in that curl as \(t\uparrow T\) rules out the candidate regardless of pressure. No singular velocity with an admissible force was constructed. Even such a construction would still require proving that no other global smooth solution exists for the same data.
