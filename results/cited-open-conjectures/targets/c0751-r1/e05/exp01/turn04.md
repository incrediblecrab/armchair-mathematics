REPORT:

**Every one-band lift of \(S_{18}\) has an odd plane direction**, with no bound on the positive integer band lengths and no rationality assumption on the starts. The hypothesis holds: this family gives no counterexample to Question 1.1. The general question remains unresolved.

Index the points from 0 in the paper’s printed order. Write \(w_i=L_i-1\) and \(c_i=a_i+w_i/2\). There are 28 twice-determined base directions. For chords \(i\to j,\ k\to l\) of displacements \(gd,td\), the minimum and maximum lifted slopes must match; otherwise an extreme slope gives a single collision. This yields
\[
t(w_i+w_j)=g(w_k+w_l),\qquad t(c_j-c_i)=g(c_l-c_k).
\]
Exact row reduction gave width rank 12 and midpoint rank 14 after subtracting the affine height through midpoints \(0,1,12\). The lengths necessarily have the form
\[
(K,H,Z,Y,Z,V,Y,Y,U,Z,Y,Z,H,K,A,A,B,B).
\]
The 16 columns other than 5 and 8 form a centrally symmetric set about the origin, and \(c_7-c_5=c_{10}\). Horizontal normals give counts \(8,10,12,14,16\) in respectively \(2,2,4,4,28\) directions, and 18 otherwise.

The only unequal chord-scale ratio is \(1:2\). The two distinct short/long endpoint-length patterns are \((U,Y;H,V)\) and \((V,Z;K,U)\). For each pattern \((a,b;c,d)\), equality of collision parities after aligning minima requires
\[
(1+X^{2a})(1+X^{2b})=(1+X^c)(1+X^d)(1+X^2)\quad\text{over }\mathbb F_2.
\]
Two of \(c,d,2\) must coincide. Carry that pair and match the resulting two exponents to \(2a,2b\) in either order. The \(6^2=36\) combinations gave 15 distinct parameterizations after elementary positivity, integrality, and even-total-size checks. Eleven force \(U=V\); the other four reduce, up to reflection \(y\mapsto-y\), to
\[
(U,V,Y,Z,H,K)=(2,2q,q,2,2,4q),\qquad q\ge1.
\]

**If \(U=V\),** columns 5 and 8 together are symmetric about their common midpoint \(E\). Choose a nonzero normal perpendicular to \(E\) and to any point of the 16-column core. Both projected sets are symmetric about zero, and the chosen core point projects to zero. Their union therefore has odd cardinality.

**For the remaining family, three slopes suffice.** Count occupied lines parallel to \((1,-2,s)\) by shifting each band start to \(a_i-sx_i\) on its base line. By central symmetry, all collision losses cancel in pairs modulo two except the overlap of bands 10 and 3, and the overlap of band 5 with the union of 7 and 16. Put \(h=s+c_{10}+q/2\). Relative to band 5, bands \(5,7,16\) start at \(0,h,2h+b\) and have lengths \(2q,q,m\), respectively, for fixed \(b\in\mathbb R\) and \(m=L_{16}\). Bands 10 and 3 have length \(q\) and start difference \(q-2h\).

At \(h=1-q\) and \(h=2q-1\), bands 10 and 3 are disjoint, while band 7 hits band 5 exactly once. If both line counts are even, band 16 must meet band 5 at both slopes, forcing \(b\in\mathbb Z\), \(b+m\ge2q-1\), and \(b\le1-2q\). At \(h=1/2\), these bounds make band 16 cover all \(2q\) levels of band 5, while bands 10 and 3 overlap in **exactly one** level. The line count is then odd. At whichever slope gives the odd count, the plane normal \((2t-s,t,1)\) gives that same count for all but finitely many real \(t\).
