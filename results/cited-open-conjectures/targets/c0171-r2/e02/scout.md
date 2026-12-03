I don’t have a counterexample to the full statement. **The two-site cloning family can be ruled out for every tree in the proposed size range:** cloning either site strictly increases \(R-\mathrm{rad}\), even after the other site has been cloned. The ear and signed-cover proposals both produce the radius effects you describe, as the following small examples show.

**1. Ears: test dumbbells as well as 2-connected cores.** Whitney’s ear construction (1932) is the classical model, but restricting the cores to 2-connected graphs would miss a useful example. Join two triangles by a bridge, take \(a\) to be a bridge endpoint and \(b\) a neighbor on its triangle, and set \(L=2\). The distinguished cycle has radius \(1\), but the graph has radius \(2\): \(a\) sees every vertex within two steps, and no vertex is universal. A complementary 2-connected test family starts with a triangular prism and deletes one matching edge, preserving both disjoint triangles while creating unequal terminal degrees.

There is also a sharper stopping rule. Write \(\rho_L=\lfloor(L+s)/2\rfloor\). The retraction gives the lower bound, and testing just the two terminals gives the upper bound
\[
\rho_L\le \mathrm{rad}(G_L)\le
\max\!\left\{\rho_L,\min\{\mathrm{ecc}_H(a),\mathrm{ecc}_H(b)\}\right\}.
\]
Indeed, either terminal reaches every ear vertex within \(\rho_L\) along the distinguished cycle. Thus the parity gap stabilizes as soon as \(\rho_L\) reaches the **smaller terminal eccentricity**.

**2. False twins: an exact exclusion.** Put \(D=\mathrm{diam}(U)\). Before cloning, the tree-center theorem gives \(\mathrm{rad}(T)=D+1\), and summing the edges at each original vertex gives
\[
R(T)=\tfrac12+\sum_{x\in U}\sqrt{d_U(x)/2}.
\]
The diameter path contributes at least \(D-1+\sqrt2\) to the sum, and at least one off-path vertex contributes \(1/\sqrt2\). Hence \(R(T)-\mathrm{rad}(T)\ge 3/\sqrt2-3/2>0\).

Now increase the multiplicity \(p\) of a marked site of degree \(k\). At each incident subdivision vertex, let \(t,d\) be the multiplicity and degree of the site on the other side. The entire contribution there is
\[
F(p)=\frac{p/\sqrt{k}+t/\sqrt d}{\sqrt{p+t}},\qquad
F(p+1)>F(p)\iff
\sqrt{k/d}<1+\frac{\sqrt{(p+t)(p+t+1)}}{t}.
\]
The two marked degrees sum to at most \(|U|\le13\), so \(k\le10\). At an unshared subdivision vertex, \(t=1\), and \(\sqrt{10}<1+\sqrt6\) proves the inequality. At the shared vertex, \(d\ge3\), so the left side is at most \(\sqrt{10/3}<2\), while the right side exceeds \(2\). These are all the affected edges. Thus every increment strictly raises \(R\); the radius stays fixed because distinct-site distances are unchanged and same-site twins are only two steps apart. This excludes **all** multiplicities, not just those up to 12.

**3. Signed covers: move the sole unbalanced cycle from the middle to an end.** Harary’s signed-graph balance theory (1953) supplies the switching framework. Take the seven-vertex cactus consisting of triangles \(xab,\ xyz,\ ycd\), with no other edges. If \(xy\) is the sole negative edge, the middle triangle lifts to a hexagon. The attached triangles retract to their attachment vertices, and either copy of \(z\) has eccentricity \(3\), so the radius is \(3\). If \(ab\) is instead the sole negative edge, the end triangle lifts to a hexagon with depth-two branches at opposite copies of \(x\). The far branch tips are seven apart, and a hexagon neighbor of \(x\) has eccentricity \(4\), so the radius is \(4\).

Both covers have exactly \(2R(H)=5/2+3\sqrt2\). This is a concrete check that **where** the unbalanced cycle sits matters at fixed degree cost, though neither signing violates the inequality.
