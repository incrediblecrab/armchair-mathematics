REPORT:

**No counterexample in the prescribed grid.** All 1,728 parameter tuples had strictly positive gap \(R-1-\lambda_2\). At each tested \(k_1\), the symmetric single-port control had the smallest gap. All 956 even-order noncontrols also had a strictly larger gap than the symmetric control on the same number of vertices.

The closest case was **two copies of \(K_{1025}\) joined by one edge**. Edge counts and the quotient give
\[
R=1023+\frac{64}{\sqrt{1025}}+\frac1{1025},
\qquad \lambda_2=511+32\sqrt{257},
\qquad
\frac{974421725}{10^{12}}\le R-1-\lambda_2\le\frac{974421729}{10^{12}}.
\]
At every tested scale, the closest noncontrol was obtained by deleting one port-to-clique edge from the control, up to swapping sides. At \(k_1=k_2=1024\), that deletion **increased** the gap to between \(2351852054/10^{12}\) and \(2351852058/10^{12}\).

The signs were certified without floating point: integer square roots bounded each edge-class contribution to \(R\), and Sturm counts on the tridiagonal equitable quotient enclosed \(\lambda_2\) to width \(10^{-12}\). The shrinking positive gaps support tightness, not falsity; the unequal-port hypothesis is ruled out on this grid, not for untested parameters.
