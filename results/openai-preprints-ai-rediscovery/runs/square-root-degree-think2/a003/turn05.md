REPORT: Neither `answer_P` nor `answer_notP` was proved. Lean verified `AffineShell.affine_shell_bound` and its consequence `one_nonlinear_level`: if the Fourier support lies on levels \(0,1,k\), with \(k\ge1\), then
\[
k|\widehat f(\varnothing)|+(k-1)A\le k,\qquad A=\sum_i|\widehat f(\{i\})|.
\]

`ActiveOddMask.signed_projection_bound` also checked: after aligning singleton signs, any coordinate set with singleton mass greater than one contains an odd nonlinear mask with **negative** coefficient. `small_excess_weighted` rules out every weighted violation when \(A\le1+\eta(m-1)/2\), where \(\eta\ge0\) lower-bounds the nonzero singleton magnitudes and \(m\) lower-bounds the size of every supported odd nonlinear mask contained in those active coordinates.

The only final compiler error was in `integral_cover_bound`: replace `add_le_add_right H _` with `add_le_add H (le_refl _)`. This repair and the dependent `fractional_obstruction` were not reverified. The next search can minimize \(\sum_i|\widehat f(\{i\})|z_i\) over \(0\le z_i\le1\), imposing \(\sum_{i\in U}z_i\ge |U|-\sqrt{|U|}\) for every subset \(U\) of a supported mask. An optimum of at least \(A-1\) excludes that table; a smaller optimum still requires actual weights satisfying the quadratic support constraints and giving gain greater than one.
