REPORT: Neither `answer_notP` nor `answer_P` was proved. Two lemmas compiled without `sorry`: `translating_core_datum` constructs a smooth, divergence-free, compactly supported admissible velocity equal to \(a e_1\) on \(B_r(0)\) and zero outside \(B_{2r}(0)\); `EulerGlobalSol.material_pair_pressure_test` gives a necessary inequality for two distinct material particles.

Take \(a=1\), \(r=1/4\), and particles initially at \(0\) and \(e_1\). Their initial logarithmic separation rate is \(-1\). Write \(z,w,g\) for their position, velocity, and pressure-gradient differences, and \(w_\perp\) for the component of \(w\) perpendicular to \(z\). If the paths exist and remain distinct through \(T=2\), the compiled test with \(\phi(t)=1-t/2\) gives, for every continuous lower bound \(k(t)\le (z\cdot g-\lVert w_\perp\rVert^2)/\lVert z\rVert^2\),
\[
\int_0^2(1-t/2)^2 k(t)\,dt\le -\tfrac12.
\]

The remaining gap is to construct those paths in every putative global solution for this datum and derive a lower bound whose weighted integral is **strictly greater than \(-1/2\)**. The attempted `translating_ball_pressure_sample` did not compile. Even if repaired, it would bound only \(\lVert g\rVert\) from below at one time; it would not control the sign of \(z\cdot g\) or the transverse motion. The next target is therefore a time-integrated estimate for that signed quantity on the same pair of paths.
