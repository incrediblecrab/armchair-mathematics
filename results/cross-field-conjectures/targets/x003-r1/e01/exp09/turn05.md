REPORT:

**The rotated two-parameter family has maximum exactly \(3\).** An exact computation covered every \(u,v,w\ge0\) with \(u+v+w=1\) and every real rotation \(R\), not just rational quaternion rotations. This rules out the proposed family as a source of counterexamples; it does not prove the conjecture for arbitrary lattices.

The exact grid search found **0 products above \(3\)** and **3 equal to \(3\)** in 1,663,449 shape–rotation tests. Rotation improved on the same shape’s unrotated product in 70,087 cases, but never crossed the bound. At \(u=v=w=1/3\), both \(R=I\) and the rotation represented by quaternion \((4,-1,-1,-1)\) gave primal systole \(2\) and dual systole \(3/2\), by enumeration of all \(0<\|z\|_\infty\le4\) with the coefficient bound checked. The asymmetric point \((u,v,w)=(1/6,1/2,1/3)\) also attained \(3\) at \(R=I\).

The continuous upper bound came from a joint subdivision of the shape triangle and quaternion rotation chart. After symmetry reduction, 6,345,109 terminal cells had direct interval upper bounds on primal and dual vector lengths whose product was at most \(3\). Another 432,299 cells used a common-orthant certificate: convex combinations \(x,y\) of the respective primal and dual vectors are parallel with \(x\cdot y=1\). Since the \(\ell_1\) norm is linear within each group’s orthant, the two systoles are at most \(\|x\|_1,\|y\|_1\), and
\[
\|x\|_1\|y\|_1=\frac{\|x\|_1^2}{\|x\|_2^2}\le3.
\]
Exact polynomial sign checks verified all 25 such certificate types on the closed simplex. **No cell remained undecided**, and the upper bound did not assume the seven original contacts stayed shortest after rotation.
