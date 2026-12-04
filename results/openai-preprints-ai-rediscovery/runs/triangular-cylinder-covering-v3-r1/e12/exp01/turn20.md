REPORT:

Neither `answer_P` nor `answer_notP` was proved in Lean. The strongest result is an **exact exclusion for arbitrary Borel bases**, not just for mesh assignments: on the regular tetrahedron, the proposed five-axis menu has optimum exactly \(A_{\min}/2\) at both \(\eta=1/8\) and \(\eta=3/8\). The exclusion survives independent perturbations of all three oblique slopes.

Write the three slope centers as \((1/2+\eta,1/2-\eta),(-1/2,-1/2),(-1/2,1/2)\). The certificate allows any finite number of axes from the union of the three closed \(\ell^\infty\)-boxes of radius \(r\) around these centers, together with the two horizontal edge axes.

| \(\eta\) | Certified radius \(r\) | Probability-table denominator | Upper bound \(L\) on nominal oblique line integrals |
|---|---:|---:|---:|
| \(1/8\) | \(2^{-27}\) | \(4096\) | \(511/512\) |
| \(3/8\) | \(2^{-23}\) | \(1024\) | \(95/96\) |

Both center menus genuinely pass all three matching screens. In the primary matching, the three slopes have a positive dependence with weights \((1,1,2\eta)\). In each other matching, the two retained edges give opposite slopes \(\pm(1/2,-1/2)\). For an original oblique slope \((p,q)\), the sum of its new coordinates is \(1/(p+q)\) in one matching and \(1/(p-q)\) in the other, omitting horizontal directions. Both signs occur in each case.

**Density certificate.** Normalize the diameter to one and use coordinates \(tc+xu+yv\), with \(c,u,v\) orthogonal, \(\|u\|=\|v\|=1\), \(\|c\|^2=1/2\), and \(J=|\det(c,u,v)|\). The slice widths are \(1-t,t\), and \(V=J/6\). The minimum shadow is \(3V=J/2\): in a unit direction the brightness is \(3V\) times the sum \(s\) of the positive barycentric derivatives, by the projected-face area formula. Dividing the direction by \(s\) expresses it as a difference of two tetrahedron points, so \(s\ge1\), with equality along an edge.

Use 16 slabs indexed by \(z=0,\ldots,15\), and put \(h_z=\max(z,15-z)\). Below \(t=1/2\), retain the centered rectangle of widths \(h_z/16,t\); above, retain widths \(1-t,h_z/16\). Split each width into sevenths. On cell \((z,i,j)\) use physical-volume density
\[
\rho_{zij}=\frac{112}{h_z}b_{zij},
\]
zero outside the retained cells. The two explicit \(16\times7\times7\) rational tables \(b\) are the compressed numerator arrays in output 19, in \((z,i,j)\) order.

Below \(1/2\), each column of \(b_z\) sums to one and each row sums to at most \(h_z/(16-h_z)\); above, exchange rows and columns. These are integer-checked constraints. Below \(1/2\), integration along \(u\) therefore gives one throughout the interior of the retained \(y\)-interval, while integration along \(v\) gives at most \(16t/(16-h_z)\le1\). Above \(1/2\) the roles reverse. Cell boundaries may be discarded. The mass is consequently
\[
J\int_0^1\min(t,1-t)\,dt=J/4=A_{\min}/2.
\]

For each nominal oblique direction, turn 19 checked its line integrals as follows. In intercept coordinates \((x-pt,y-qt)\), overlay the projected cell edges. On each open arrangement face, the entry and exit facets of every intersected cell are fixed, so its chord time is affine. It suffices to bound the sum at arrangement vertices: using closed cells there can only increase the limiting contributions, including at tangent walls. The calculation enumerated intersections in integer homogeneous coordinates, rounded chord endpoints **outward** in units of \(2^{-17}\) of a slab, and rounded densities **upward** in units of \(2^{-20}\). Multiplication by \(\sqrt{1/2+p^2+q^2}\) converts time to arclength. The largest certified squared upper bounds, respectively, were
\[
\frac{38533347049024258281340017}{2^{85}},
\qquad
\frac{37800361377236919402233225}{2^{85}}.
\]
These imply the displayed bounds \(L\). The numerical optimizer selected the tables; its tolerances are not used in these inequalities.

**Why the slope boxes are valid.** Compare a perturbed line to a nominal line at \(t=1/2\). In each coordinate, all nominal tangent walls, if present, impose the same direction of inequality. Shift the nominal intercept by \(r/2\) toward their inside. Throughout \(0\le t\le1\), the coordinate discrepancy is then at most \(r\), and a tangent wall cannot reject the nominal line where it accepted the perturbed one. Every nontangent wall has absolute relative slope at least \(g=1/56\) for the first menu and \(g=3/56\) for the second. Relaxing its inequality by \(r\) moves a time endpoint by at most \(r/g\). Thus each cell gains at most \(2r/g\) in chord time, even if its nominal chord was empty. The new speed is at most twice one and at most \(1+3r\) times the nominal speed. Since
\[
\sum_{zij}\rho_{zij}=1568\sum_{h=8}^{15}\frac1h<1140,
\]
the perturbed line integral is at most \((1+3r)L+4r(1140)/g<1\) in both rows.

Orthogonal Fubini now bounds the mass of every allowed cylinder by its base area. Summing over a cover gives the claimed lower bound without any restriction on how cylinders divide the tetrahedron. It is attained: use \(u\) below \(1/2\) and \(v\) above, at cost \(J/8\) each.

**What remains.** The mesh exclusions cover more slopes but fewer covers. In particular, turn 13 certified the benchmark on the \(8\times6\times6\) mesh for independently variable oblique slopes with \(1/4\le |p|,|q|\le3/4\). It routed whole-cell demands by integer flow into inner projected areas common to each slope box. That argument does not price a cell split among several cylinders. At \(\eta=1/32\), turn 12 still excluded a deficit on the \(12\times10\times10\) mesh, but the continuous-density search did not certify the menu. Failure to find that density is not evidence of a cheaper cover. The two certified neighborhoods are dead ends for a counterexample; the smaller tilt, other surrounding menus, and the general proposition remain unresolved.
