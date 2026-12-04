REPORT: Neither `answer_P` nor `answer_notP` was proved. Lean verified `uniform_cube_projected_lattice_counts`: for every surjective linear chart \(q:\mathbb R^3\to\mathbb R^2\) sending \(\mathbb Z^3\) into \(\mathbb Z^2\), a uniform shift \(t\in[0,1)^3\) satisfies
\[
\mathbb E_t\,\#\bigl(B\cap(x+qt+\mathbb Z^2)\bigr)=|B|
\]
for every measurable planar base \(B\) and offset \(x\). The same shift law works for all such charts; independence is not needed. Lean also verified `simultaneous_projected_lattice_counts`, which gives a common shift law for any finite family of surjective charts without the integrality assumption.

The complementary-shift arithmetic lemma passed: the two tetrahedral offset thresholds sum to at least \(256\). The combined theorem `antithetic_finite_grid_cover_rounding` did not compile. Four proof steps remain there: monotonicity under multiplication by a weight, measurability of the weighted sum, splitting its integral, and rewriting \(q(1-t)=q(1)-q(t)\).

The next step is to finish that rounding lemma and verify the integer line-count lower bounds for each offset type in the regular tetrahedron’s nine-direction menu. Together with the projected lattice cell areas, those bounds would prove the sharp half-shadow inequality for that menu. They would not establish it for unrestricted axes or general convex bodies.
