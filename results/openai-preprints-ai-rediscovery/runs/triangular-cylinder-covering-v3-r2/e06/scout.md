**The general bound I know is \(1/3\), and \(1/2\) is the largest possible universal constant.** Bezdek and Litvak, in *Covering convex bodies by cylinders and lattice points by flats*, prove the stronger, direction-normalized inequality
\[
\sum_i \frac{\operatorname{area}(B_i)}
                 {\operatorname{area}(\pi_{u_i}K)}\ge \frac13.
\]
For ellipsoids they prove the same inequality with right side \(1\). Their general bound uses the Rogers–Shephard projection–section inequality: if \(L_u\) is the longest chord parallel to \(u\), then \(L_u\operatorname{area}(\pi_u K)\le 3\operatorname{vol}(K)\), while cylinder \(i\) covers volume at most \(L_{u_i}\operatorname{area}(B_i)\). I do not know a published resolution at \(1/2\), and have no Lean proof of either answer.

**Coplanar axes already give the sharp \(1/2\) bound.** This is a deduction from Bang’s plank theorem, not a separate literature attribution. Slice \(K\) by planes parallel to all the axes, over a height interval of length \(h\). Write \(w_v(t)\) for the slice width in planar direction \(v\), and \(w(t)=\min_v w_v(t)\). At height \(t\), the cylinders cover the slice by parallel-line families. Bang’s theorem gives total transverse length at least \(w(t)\): for Borel transverse sets, cover them by open intervals with arbitrarily small excess length and use compactness of the slice to take a finite subcover. Integration gives \(\sum_i\operatorname{area}(B_i)\ge\int w(t)\,dt\).

Each \(w_v\) is concave by convexity of \(K\), and their pointwise minimum \(w\) is concave too. Choose \(v\) minimizing width at the middle height \(t_0\). The vertical projection onto the plane spanned by \(v\) and the height direction has area \(\int w_v(t)\,dt\). Thus Jensen’s inequality and the triangular lower bound for a nonnegative concave function give
\[
A_{\min}(K)\le \int w_v(t)\,dt\le h w(t_0)
       \le 2\int w(t)\,dt.
\]
In particular, a counterexample needs at least three linearly independent axes.

An exact seed for the backwards search is \(K=\operatorname{conv}\{(\pm1,0,0),(0,\pm1,1)\}\). Cover its lower half by an \(x\)-axis cylinder and its upper half by a \(y\)-axis cylinder. The triangular bases each have area \(1/4\). By Cauchy’s polytope projection formula its brightness at a unit vector \((a,b,c)\) is
\[
\max(|a|,|c|)+\max(|b|,|c|).
\]
Its square is at least \(a^2+b^2+c^2\), and equality is attained at \((1,0,0)\). So this is an actual equality case, not a limiting configuration.

**1. Parallelepipeds and zonotopes.** The proposed box calculation checks algebraically: the general shadow formula is \(4|\det T|\,\|T^{-1}u\|_1\), whose minimum is \(4|\det T|/\max_i\|Te_i\|_2\). The adjugate identity follows from \(\operatorname{tr}H=3\). The ellipsoid covering step is exactly the Bezdek–Litvak ellipsoid result; the proposed \(S^3\) marginal gives a direct proof. Together these give the claimed \(\pi\sqrt3/8\) bound for boxes, informally.

For the four-generator test, there is an **exact semidefinite program** for the proposed ellipsoid ansatz. Set \(M=VQV^\top\), with \(Q\succeq0\) and \(\operatorname{diag}Q=1\). Maximize \(c\ge0\) subject to
\[
M\succeq sI,\qquad
(\operatorname{tr}M)I-M\succeq(s+t)I,\qquad
\begin{pmatrix}s&c\\c&t\end{pmatrix}\succeq0 .
\]
Indeed, if \(\lambda_1\le\lambda_2\le\lambda_3\) are the eigenvalues of \(M\), these constraints give \(c^2\le st\le s(\lambda_1+\lambda_2-s)\le\lambda_1\lambda_2\); conversely choose \(s=\lambda_1,t=\lambda_2\). The optimum \(\pi c\) is therefore exactly the best minimum shadow in this ansatz. Compare it to the zonotope brightness formula \(4\sum_{i<j}|u\cdot(v_i\times v_j)|\), minimized over unit \(u\). Failure of this test would rule out the proposed certificate for that body, **not** prove `answer_notP`.

**2. Backwards polytope search.** The relevant theorem is separation from the **open** positive orthant. For each facet tuple, the affine image \(z\mapsto(g_{1j_1}(z),g_{2j_2}(z),g_{3j_3}(z))\) of a candidate convex hull must miss that orthant. Separation gives exactly the proposed nonnegative weights summing to one, with weighted sum nonpositive on every vertex. Thus the rational LP certificate is necessary as well as sufficient for a fixed rational hull; it handles boundary contacts without a strict margin. For a full-dimensional bounded output polytope, Cauchy’s formula makes brightness linear on each facet-normal sign cone. Its spherical minimum occurs on an extreme ray, so cross products of nonparallel facet normals suffice for the exact comparison.

**3. Three-axis grids.** The shared-coordinate sampling argument preserves integrality: sample once per coordinate interval, so a selected pair cell is charged once regardless of how many boxes use it. After fixing the \(xy\) selections, the remaining problem in each \(z\)-layer is precisely weighted bipartite vertex cover, hence an \(s\)-\(t\) min-cut by weighted König duality. That integrality result applies **after** conditioning; it does not justify replacing the original three-way hitting problem by its fractional relaxation. An inner grid certifies lower bounds for the body, while a counterexample needs an outer cover or a separate all-point coverage certificate.
