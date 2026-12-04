REPORT:

Neither `answer_P` nor `answer_notP` was proved. For a **regular tetrahedron** and arbitrary measurable cylinder bases using the six edge and three opposite-edge-midpoint directions, the exact computation gives
\[
\mathrm{totalArea}\ \ge\ \frac{24992567}{25000000}\,\frac{A_{\min}}2
=0.99970268\,\frac{A_{\min}}2.
\]
There are two distinct limitations: the requested overlay relaxation is feasible strictly below half, and the stronger weighted-volume test cannot attain half with any single density on the finite rational grids tested here.

**Slab identity and required spend.** Write \(V\) and \(D\) for the volume and diameter of a tetrahedron, and normalize a barycentric displacement \(d\) by \(\sum_i(d_i)_+=1\). For \(C=\{\lambda_j\le t\}\) inside the simplex, membership in \(C\cap(C-rd)\) requires \(\lambda_i\ge r(-d_i)_+\). Subtracting these lower bounds leaves nonnegative coordinates of sum \(1-r\), with coordinate \(j\) bounded above by \(t-r|d_j|\). Removing the simplex above that cutoff gives exactly
\[
\frac{\operatorname{vol}(C\cap(C-rd))}{V}
=(1-r)^3-\bigl(1-r-(t-r|d_j|)_+\bigr)_+^3.
\]
For the whole tetrahedron, the overlap is \(V(1-r)^3\). Its loss derivative at zero, by integration along chords, is the shadow area times the physical length of \(d\), hence equals \(3V\). That length is at most \(D\), since \(d\) is the difference of two convex combinations of vertices, and a longest edge attains \(D\). Thus \(h:=A_{\min}/2=3V/(2D)\).

At \(t=1/4\), the slab has volume \(37V/64\). Directions with \(|d_j|\ge3/4\) have slab chords of physical length at most \(D/3\); all others have chords at most \(D\). If the latter directions spend area \(G_j\) and the total budget is at most \(h\), covering implies
\[
37V/64\le DG_j+(D/3)(h-G_j)=V/2+(2D/3)G_j.
\]
Consequently **\(G_j\ge5h/64\) for every \(j\)**.

**The shared overlay variables do not suffice.** For edge \(01\), use shadow coordinates \(x=\lambda_2,\ y=\lambda_3\). Split \(x+y\le1/2\) into its two triangles along \(x=y\). Assign each triangle the coordinate area \(t^2/16\), with \(t=8/15\); assign zero to every other atom. Transport this assignment to all six edges and spend nothing on midpoint axes. The edge shadow has coordinate area \(1/2\) and physical area \(A_{\min}\), so the total spend is \(3t^2h=64h/75\).

For each test region and triangle separately, a homothetic copy of ratio \(t\) about any of the triangle’s vertices witnesses achievable capture at that assigned area. Turn 1 took the best of the three witnesses. The calculation integrates in \(\lambda_0\): clip to the polygons on which the upper and lower chord endpoints are fixed affine functions, then integrate their difference on each triangle as area times the mean of its three vertex values. By permutation symmetry the capture-to-demand ratio is constant within each test orbit. The exact lower bounds were:

| Test region | Sum of capture caps / required volume |
|---|---:|
| Parent tetrahedron or central octahedron | \(1184/1125\) |
| Each \(1/4\)-slab | \(219/185\) |
| Each of the four corner or eight central tetrahedra | \(1856/1125\) |

All exceed one. The **area** on each atom is shared across every test, but its optimizing **subset** can differ between tests. This is a feasibility witness for the relaxation, not a cylinder cover.

**Stronger nine-direction bound.** Turn 7 used one nonnegative density for all tests, constant on cells indexed by the sorted tuple of \(\lfloor n\lambda_i\rfloor\). The solver only proposed weights; after rounding them to integers, the mass and both chord caps were recomputed with integer arithmetic. At \(n=58\) the resulting triple was
\[
(M,E,J)=(2926680000172,\ 580000004,\ 820487812).
\]
Here the weighted mass is \(VM/n^3\). Indeed, a cell with unsorted index \(a\) has volume in units \(V/n^3\) equal to \(1,4,1\) for \(n-\sum a_i=1,2,3\), respectively, by inclusion-exclusion in the unit cube slice.

The physical line caps are \(DE/n\) on edges and \(DJ/(\sqrt2\,n)\) on midpoint axes. For the edge check, fix bins \(a,b\) of the two stationary coordinates. The chord integral interpolates linearly between its values at integral remaining sums \(L=n-a-b-j,\ j=0,1,2\); the row at \(L>0\) sums the weights indexed by \((i,L-1-i,a,b)\) for \(0\le i<L\). For a midpoint check, put \(p=n|\lambda_0-\lambda_1|,\ q=n|\lambda_2-\lambda_3|\). The cut heights in \(n(\lambda_0+\lambda_1)\) are \(2k\pm p\) and \(n-2k\pm q\). Their order is fixed on each offset polygon, so the integral is affine there. The vertices are integral: the arrangement lines are \(p,q\) integral or \(p\pm q\in n+2\mathbb Z\), with \(n\) even. Thus the finite row maxima bound the full integrals, not just sampled chords. Integrating over the covering bases gives
\[
\frac{\mathrm{totalArea}}h
\ge \frac{2M}{3n^2}\min\{1/E,\sqrt2/J\}
\ge \frac{24992567}{25000000}.
\]

**Why a finite rational grid cannot close the gap by this density test.** Normalize the desired physical line cap to \(D\). Attaining half requires weighted mass \(Dh\). Put \(s=\lambda_0+\lambda_1\). The halves \(s\ge1/2\) and \(s\le1/2\) are covered by complete chords of edges \(01\) and \(23\), respectively, at total area \(h\): each base is a half-scale edge shadow. Equality therefore forces almost every selected chord to saturate.

Take the one-sided trace of a finite grid density at \(s=1/2\) from above. In coordinates \(X=\lambda_0-\lambda_1,\ Y=\lambda_2-\lambda_3\), the limiting section is the unit square \([-1/2,1/2]^2\), with physical length scale \(D/2\). Divide the trace density by two. Its horizontal line integrals are then one by saturation, while its vertical and both diagonal line integrals are at most one by the axis bounds. These assertions pass to the trace from almost every nearby slice by bounded convergence: away from the finitely many trace edges the cell value stabilizes. The resulting square measure is a probability with uniform \(Y\) marginal. Its \(X\) marginal is bounded by one on a unit interval, so it too is uniform.

Now \(U=(X+Y)/\sqrt2\) and \(W=(X-Y)/\sqrt2\) have densities bounded by one and
\[
\mathbb E[U^2]+\mathbb E[W^2]=\mathbb E[X^2]+\mathbb E[Y^2]=1/6.
\]
Any probability density \(q\le1\) has second moment at least \(1/12\), with equality only for the uniform density on \([-1/2,1/2]\): integrate \((z^2-1/4)(q(z)-\mathbf1_{[-1/2,1/2]}(z))\ge0\). Thus both diagonal marginals must be exactly uniform.

But the tested grids, including the pair-sum refinement, give a trace constant on finitely many rational polygons. Its \(U\)-marginal is continuous at \(U=1/2\): the slicing line \(X+Y=1/\sqrt2\) cannot contain an edge of a rational polygon, so each polygon’s slice length is continuous there. This contradicts the required jump of the uniform density. Hence these finite grids can yield near-half certificates but not an exact sharp one. No convergence argument establishing half, even for the nine directions, was obtained.
