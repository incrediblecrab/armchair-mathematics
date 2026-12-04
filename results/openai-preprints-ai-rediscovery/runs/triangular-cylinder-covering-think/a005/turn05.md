REPORT: Neither `answer_P` nor `answer_notP` was proved. Lean verified `opposite_edge_pair_third_axis_price`: for the tetrahedron \(0\le t\le1,\ |x-at|\le1-t,\ |y-bt|\le t\), with \(a,b\ge0\), any measurable bases \(X,Y,Z\) covering it through the coordinate pairs \((x,t),(y,t),(x,y)\) satisfy
\[
|X|+|Y|+\frac{|Z|}{2+a+b}\ge \tfrac12.
\]
Lean also verified `affine_plane_base_gram_price`: for a measurable base in an affine plane with chart vectors \(p,q\), its stated Hausdorff area equals its coordinate area times \(\sqrt{\|p\|^2\|q\|^2-\langle p,q\rangle^2}\).

On paper these results exclude a violating tetrahedral cover using two opposite edge directions and one further independent direction. In the adapted coordinates above, the three full shadows have areas \(1,1,\max(1,a)+\max(1,b)\). The last is at most \(2+a+b\), so the sum of base-to-shadow ratios is at least \(1/2\). The chart factor cancels in each ratio. This geometric corollary was not assembled in Lean.

The remaining gap is a bound for unrestricted covers. The proof tests coverage on one triangle; an additional axis parallel to that triangle gives it zero projected area, so the same estimate cannot charge that cylinder. A next step is to bound the portions left uncovered by the two edge directions on parallel sections, integrating the contribution of tangent cylinders across sections.
