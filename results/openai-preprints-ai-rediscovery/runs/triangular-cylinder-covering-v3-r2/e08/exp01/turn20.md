REPORT:

Neither `answer_P` nor `answer_notP` is proved. The common-shift argument gives the half bound for a **regular tetrahedron covered by cylinders in its 13 edge, opposite-edge-midpoint, and vertex-to-opposite-face-centroid directions**. The finite cuts and the measure-transfer lemmas compiled in Lean; the restricted geometric conclusion below was not compiled as a single theorem about `Problem.Covers`.

**Finite cuts.** `Problem.Shift13Cut.finite_cut` (complete Lean text: Turn 19, exit 0) proves that a cover of the barycentric sites \(a+b+c+d=N\) by \(e,m,f\) lines of the three respective types satisfies
\[
10e+7m+4f\ \ge\ 110(N-9),\qquad N\in\{19,20,21\}.
\]
The following integer certificates were kernel-checked with `decide +kernel`. A row \((E,M,F;W)\) certifies \(Ee+Mm+Ff\ge W\): the sites have total weight at least \(W\), and each line carries at most the capacity for its type.

| \(N\) | \((E,M,F;W)\) | Cut |
|---|---|---:|
| 19 | \((4997,3497,1999;549336)\) | 1100 |
| 20 | \((99998,69998,39999;12086846)\), \((169998,109998,69999;20446566)\), \((409998,289999,159999;49589832)\) | 1210 |
| 21 | \((4998,3498,1999;659312)\) | 1320 |

The checker excludes every integer triple below the stated cut: for each candidate \(e,m\), it tests the **largest** \(f\) still below the cut. Thus the result does not rely on a floating-point LP optimum.

**Common-shift transfer.** Let \(T\) be a nondegenerate tetrahedron of volume \(V\). For a barycentric primitive direction \(d\), write \(u=\sum_j d_jv_j\) for its physical generator before mesh scaling, not its unit vector. Use ordered coordinates \(0\le Z\le Y\le X\le22\), with successive physical mesh steps \((v_{j+1}-v_j)/22\). Choose one uniform shift \((x,y,z)\in[0,1)^3\) for all cylinders. Put \(r=1_{x<y}\), \(s=1_{y<z}\), and \(N=21-r-s\). The shifted sites
\[
(X,Y,Z)=(b+c+d+r+s+x,\ c+d+s+y,\ d+z),\qquad a+b+c+d=N,
\]
lie in the ordered tetrahedron. Turn 18 verifies this in `Shift13Bridge.sample_inside`, and `label_fiber` and `identifies_axes` identify the sampled lines with those of the finite cut.

Each of the 13 ordered-coordinate generators has a pivot coordinate equal to \(1\). Write the generator pivot-first as \((1,h)\), \(h\in\mathbb Z^2\), and the same shift in these coordinates as \((t,y')\). The transverse labels of the shifted lines are exactly
\[
g+y'-th,\qquad g\in\mathbb Z^2.
\]
Conditional on \(t\), \(y'\) is uniform on the unit square. For every Borel transverse base \(S\), translating that square by \(g-th\) and summing over \(g\) tiles the plane. Hence the expected line count is \(\operatorname{area}(S)\) in transverse coordinates. This is uniformity **modulo the projected lattice**; the projection of the original cube need not itself be uniform.

In physical coordinates the transverse cell area is the mesh cell volume divided by the primitive line step:
\[
|\det M|=\frac{6V/22^3}{\|u\|/22}=\frac{6V}{484\|u\|}.
\]
The determinant identity is `Shift13Axes.projected_mesh_covolume` (Turn 12). `Shift13Measure.physical_count` (Turn 16) proves the expected count is \( |\det M|^{-1}\,\texttt{Measure.euclideanHausdorffMeasure 2 B}\), including the transfer from planar volume to the specified ambient Hausdorff measure.

For each shift, retain only lines meeting a sample site whose projected foot belongs to the corresponding cylinder base. These finitely many lines cover all sample sites. Counting additional lines or counting a line in two cylinders can only increase the price. The three levels have probabilities \(1/6,2/3,1/6\) by the six equally likely strict orders of \(x,y,z\). Thus the expected cut in units of \(e+0.7m+0.4f\) is at least \(121\). Linearity of expectation, without independence between cylinders, gives
\[
\boxed{\displaystyle \sum_i c_i\|u_i\|\operatorname{area}(B_i)\ \ge\ \frac{121\cdot6V}{484}=\frac{3V}{2}},
\qquad c_i\in\{1,7/10,2/5\}.
\]

**Scope.** If \(D=\operatorname{diam}(T)\) and \(c_i\|u_i\|\le D\) for each cylinder, the boxed inequality yields total area at least \(3V/(2D)\). Projection along a longest edge identifies its two endpoints and leaves a triangle of area \(3V/D\), by the tetrahedral determinant formula. Hence \(3V/(2D)\ge A_{\min}(T)/2\). For a regular tetrahedron the three primitive lengths are \(D,\sqrt2D,\sqrt6D\); the coefficient test passes for all 13 axes (`Shift13Axes.regular_lengths`, Turn 12).

The remaining obstacle is not shift uniformity. An off-list cylinder can cover sample sites without contributing a line of any type charged by `finite_cut`. There is no cut here for those axes, nor a reduction from arbitrary convex bodies to these tetrahedra.
