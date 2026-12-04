REPORT:

**The six-direction hypothesis succeeds at beating the best CHSH pair, but produced no counterexample to Eq. (20).** Of 1,500 rational Alice configurations and normalized diagonal witnesses \(W\), exact certificates gave \(L=C\) in 1,464 cases and \(C<L\leq1\) in 36. Of the 36 strict cases, 34 came from perturbed icosahedral lines, one from three pairs near a common plane, and one from three planes sharing an axis. None came from the independent-plane or unrestricted random starts.

**An exact six-row witness for \(L>C\).** Let \(\phi=(1+\sqrt5)/2\). Take the rows of \(U\) to be the normalized cyclic shifts of \((0,1,\pm\phi)\), ordered by right shift \(0,1,2\), minus first within each pair. Set \(W=I_3/\sqrt3\). Let \(O(h)\) be the orbit of \(h\) under signed permutations preserving \(UU^T\), identifying \(h\) with \(-h\). Construct the following \(6\times36\) matrix \(M\), taking one column per orbit member:

| Orbit representative \(h\) | Orbit size | Column for member \(g\) |
|---|---:|---|
| \((0,0,0,0,1,1)\) | 15 | \(g/33\) |
| \((0,0,1,-1,-1,-1)\) | 15 | \(g/66\) |
| \((1,-1,-1,-1,-1,1)\) | 6 | \(g/66\) |

Take Bob’s row for \(g\) to be \(U^Tg/\|U^Tg\|_2\). The 32 classical scores \(\|M^Ts\|_1\) are **\(1\) with multiplicity 26 and \(9/11\) with multiplicity 6**, so \(\beta_C=1\). Put
\[
a=\sqrt{18+6\sqrt5},\qquad b=\sqrt{150-30\sqrt5},\qquad c=\sqrt{75+30\sqrt5}.
\]
The exact results are
\[
L=\frac{a+b+c}{33},\qquad C=\sqrt{\frac{1+2/\sqrt5}{3}},\qquad
U^TMV=\frac{L}{\sqrt3}I_3.
\]
Thus \(L-C>12338897746/10^{12}\), but the actual squared Frobenius norm is **\(L^2<1=\beta_C^2\)**.

Here \(L\) is the full 3,254-ray optimum, not just this matrix’s projected value. A dual certificate assigns total masses
\[
\frac{-30a+3b+14c}{66},\qquad
\frac{27a-6b-6c}{66},\qquad
\frac{5a+5b-6c}{66}
\]
uniformly on the sign orbits represented by \(+-----,\ +----+,\ +--+--\), respectively, and zero elsewhere. These masses sum to \(L\); the dual inequalities were checked exactly on all 83 ray orbits. The separation survives symmetry breaking: moving each Alice row by at most \(1/2048\) and allowing any normalized \(W\) with \(\sigma_{\max}/\sigma_{\min}\le26/25\) still gives **\(L-C>0.000772453\) and \(L<0.829822351\)**.

**Approaching \(1\) did not reverse the inequality.** One explicit family uses \(W\propto\operatorname{diag}(1,t,t/2)\), normalized in Frobenius norm, and Alice rows
\[
(3,4,0)/5,\quad (p,q,0),\quad(p,-q,0),\quad(0,4,3)/5,\quad(0,0,1),\quad(-4,0,3)/5,
\qquad (p,q)=\frac{(16-t^2,8t)}{16+t^2}.
\]
For every \(0<t\le1/2048\), exact polynomial checks give
\[
L-C\ \ge\ \frac{1507}{78000}t^2,\qquad
1-L\ \ge\ \frac{15167}{66560}t^2.
\]
So even arbitrarily close to \(1\), beating every single pair and violating Eq. (20) are distinct.

Finally, three-start unrestricted alternating Gram SDPs were run on all 162 retained sample vertices and on a separate batch of 43 icosahedral vertices exposed by objective perturbations. Every vertex reached squared ratio \(1\) to numerical tolerance; the largest returned was \(1.0000000000000004\), not a certified excess. These are local searches, not global upper bounds. The evidence supports incompatibility with the best-pair certificate, **not** falsity of Eq. (20).
