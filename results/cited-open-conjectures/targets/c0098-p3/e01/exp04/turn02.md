REPORT:

**No parabola height lift is a counterexample.** For every prime \(p\ge5\), the set \(A_f=\{(x,x^2,f(x)):x\in\mathbb F_p\}\) determines exactly \(p\) directions if \(f\) is quadratic or lower, and at least \(p+1\) otherwise. This rules out the entire family, not the conjecture for arbitrary point sets.

The exact certificate uses just two chord lengths. The chord with endpoints indexed by \(a-t,a+t\) has normalized direction
\[
\left(1,\,2a,\,\frac{f(a+t)-f(a-t)}{2t}\right).
\]
All \(p\) second coordinates occur. Thus at most \(p\) directions forces the height slopes for \(t=1\) and \(t=2\) to agree at every \(a\). With \(Ef(x)=f(x+1)\), clearing denominators and shifting gives
\[
(E^4-2E^3+2E-I)f=(E-I)^3(E+I)f=0.
\]
Since \((E+I)^p=E^p+I=2I\), it follows that \((E-I)^3f=0\). This recurrence determines \(f\) from its first three values, so \(f\) equals the quadratic interpolating them. Conversely, for \(f(x)=u+vx+wx^2\), the lift lies in the affine plane \(z=u+vx+wy\), and its height slope is \(v+2wa\), independent of \(t\). For \(p=2,3\), any \(p\) points are coplanar.

Exact modular computation gave nullity **3** for the two-spacing constraint matrix at every prime \(5\le p\le101\). Exhaustive enumeration modulo quadratic shears gave minimum nonplanar direction counts **9** at \(p=5\) and **13** at \(p=7\). All **1,084** tested nonquadratic monomial lifts exceeded \(p\) directions.

For all **566** tested blocks \(f=1_{\{0,\ldots,r-1\}}\), \(1\le r\le(p-1)/2\), the exact count was
\[
p+r(p-r)-2\,\mathbf1_{2r=p-1}.
\]
Indeed, orienting each cross-height chord from height zero to one, its normalized slopes give both the sum and the difference of its endpoints, so all \(r(p-r)\) directions are distinct. Within the complement, distinct endpoint sums fill the integer interval \([2r+1,2p-3]\). Modulo \(p\) this covers every residue except in the balanced case, where it misses \(p-2,p-1\); neither occurs within the block either. In particular, \(r=1\) realizes \(2p-1\) directions, matching both observed minima.
