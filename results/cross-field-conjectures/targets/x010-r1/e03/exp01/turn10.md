REPORT:

**No counterexample found.** In the broad screen, 10,296 rational polygon–rate instances were tested against simultaneous side and interior additions. Across 31,967 dictionary support directions, the largest normalized numerical gain was \(1.42\times10^{-14}\). More decisively, exact computation ruled out **every** joint enlargement, not just the sampled sites, for an asymmetric triangle family and a kinetically constrained quadrilateral.

**Exact triangle result.** Let \(a,b,T>0\) and
\[
P=\operatorname{conv}\{(-a(1+T),-T),\ (b(1+T),-T),\ (0,1)\}.
\]
For every \(\rho>1\), put \(d=\min\{T,1/(\rho-1)\}\) and \(A_*=ab(1+d)\). For every \(w_1,w_2\ge0\), the unrestricted and dictionary support values are both exactly
\[
\boxed{\max\{w_2T,\;w_1A_*+w_2d\}.}
\]
The two moment pairs are attainable: \((0,T)\) by the vertical axis pair, and \((A_*,d)\) by the apex and the two slant sites at height \(-d\). Those sites are either base vertices or roots of the apex leaf equation.

For the upper bound, when \(d=T\), the side-slack products give \(B\le T\) and \(A\le ab(1+B)\), so the second design attains both maxima together. When \(d<T\), the two supporting inequalities verified symbolically over the **whole triangle** were
\[
A\le A_*,\qquad B+\frac{T-d}{A_*}A\le T.
\]
The monotonicity check includes cables between arbitrary interior sites: writing \(x=(tz,1-t)\), the pair work of each certificate factors as \(t_x t_y(z_x-z_y)(h(z_x)-h(z_y))\ge0\) for a nondecreasing \(h\). Thus mixing the two dictionary designs exhausts the upper frontier.

**Exact quadrilateral result.** For vertices \((-9,7),(-6,0),(0,-3),(6,7)\) at \(\rho=8\), the unrestricted upper frontier has successive moment pairs
\[
(0,21),\qquad
\left(\frac{1001376}{91595},\frac{4725}{2617}\right),\qquad
\left(\frac{581472}{52115},\frac{2070}{1489}\right).
\]
Dictionary force balances were checked exactly at all three points. Global monotone-field certificates bounded both intervening edges and both coordinate directions by exact quadratic maximization on their partition segments.

The cooperative-site hypothesis therefore fails throughout the triangle family and on this four-sided test: no off-dictionary pair of moments escapes dictionary domination, even after vertical rescaling. The evidence favors \(\Sigma\) in the tested cases; it does not settle the conjecture for arbitrary polygons.
