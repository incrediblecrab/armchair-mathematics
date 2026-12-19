REPORT:

The growing-group control behaves as predicted. For every \(N\ge2\), the degree-two coefficient for \(G_N=C_6\wr S_N\) has **exactly five invariant vectors in dimension \(7N+100\binom N2\)**. Its group sum is \(5\cdot6^N N!\), never zero. The invariant fraction tends to zero as \(1/(10N^2)\), but this family gives no counterexample to Question 4.36 in any degree.

The base prism is \(X=\{(x,y,z):|x|,|y|,|x-y|\le1,\ 0\le z\le1\}\) in \(\mathbb Z^3\), with generator \(r(x,y,z)=(x-y,x,z)\). The invariant triangulation cones from the top center over the bottom center fan and the six side squares, each split along the diagonal from bottom vertex \(i\) to top vertex \(i+1\) in cyclic order. This gives 18 tetrahedra, each of normalized volume one. Their \(N\)-fold joins give the invariant join triangulation. No invariant regular triangulation exists: an invariant height is constant on each rim, so it cannot select a diagonal on a side square, which has no other lattice points. A regular invariant join triangulation would restrict to one on a factor face.

For \(r^0,\ldots,r^5\), the fixed lattice-point counts at dilations one and two were \((14,2,2,2,2,2)\) and \((57,3,3,3,3,3)\). Multiplying by the homogenized determinant as in Definition 2.10 gives
\[
[t]H=(10,-1,1,2,1,-1),\qquad [t^2]H=(7,1,1,1,1,1).
\]
Both averages are \(2\). In join degree two, a single degree-two factor therefore contributes two invariants. Two distinct degree-one factors contribute \(\dim\operatorname{Sym}^2(\mathbb C^2)=3\) after independent rotations and factor exchange. Direct fixed-point enumeration on all 72 elements for \(N=2\) gave identity trace \(114\) and group sum \(360\), confirming multiplicity \(5\).

The same calculation excludes higher-degree failures here. The base has no terms above degree two because the width-one prism has no interior lattice point. On a permutation cycle of length \(\ell\), both the fixed-cone series and the determinant use the cycle product evaluated at \(t^\ell\). Thus, writing \(\overline H_N\) for the group-averaged join polynomial, the cycle index gives
\[
\sum_{N\ge0}u^N\overline H_N(t)
=\frac{1}{(1-u)(1-ut)^2(1-ut^2)^2}.
\]
Its \(u^Nt^m\) coefficient is positive for every \(0\le m\le2N\), exactly the support of the identity polynomial \((1+10t+7t^2)^N\).
