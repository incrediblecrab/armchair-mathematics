REPORT:

Neither `answer_P` nor `answer_notP` was proved. For the **unit-edge regular tetrahedron**, let \(S_*\) be the infimum of total base area over all finite cylinder covers. The exact bounds established here are
\[
\boxed{\quad
\frac{2254031}{2493750}\,\frac1{4\sqrt2}
\;\le S_*\le\frac1{4\sqrt2}.
\quad}
\]
The lower bound is \(0.90387208\ldots\) times the proposed threshold and applies to **arbitrary measurable bases and arbitrary axes**, not just mesh assignments. The threshold itself was certified for three restricted assignment problems, including one with unrestricted axes. These are geometric and computational results, not Lean proofs.

**Normalization and upper witness.** The computations used \(T\) with vertices \(000,011,101,110\), of edge length \(\sqrt2\) and volume \(1/3\). Summing the absolute projected facet areas and dividing by two gives its projection area in unit direction \(u\) as
\[
M(u)=\max\bigl(\|u\|_\infty,\|u\|_1/2\bigr).
\]
Indeed, the facet sum is one quarter of the sum of \(|\pm u_1\pm u_2\pm u_3|\) over the four sign patterns with positive sign product, which simplifies to this maximum. Since \(1\le\|u\|_\infty\|u\|_1\le 2M(u)^2\), with equality for \(u=(0,1,1)/\sqrt2\), the threshold is \(h=A_{\min}(T)/2=1/(2\sqrt2)\). Cover \(x\le1/2\) along \((0,1,1)\) and \(x\ge1/2\) along \((0,1,-1)\). Their transverse widths at \(x\) are respectively \(\sqrt2 x\) and \(\sqrt2(1-x)\); integration gives cost \(h/2\) each. Rescaling to unit edge halves all areas.

**Certificate for arbitrary covers.** In barycentric coordinates, take the nonnegative degree-18 polynomial
\[
f(\lambda)=10^{-4}\sum_{|\alpha|=18}w_{\operatorname{sort}(\alpha)}
 B^{18}_\alpha(\lambda),\qquad
 B^q_\alpha(\lambda)=\frac{q!}{\prod_i\alpha_i!}\prod_i\lambda_i^{\alpha_i},
\]
using the integer vector printed in Output 9 in lexicographic order of the sorted four-entry indices. Put volume density \(\rho=f/\sqrt2\) on \(T\), zero elsewhere. The physical distance between barycentric points \(A,B\) is \(\|A-B\|_2\): this follows from \(\sum_i(A_i-B_i)=0\) and all squared edge lengths being two. Thus the integral of \(\rho\) on a chord with endpoints \(A,B\) is \(\|H(A,B)\|_2/\sqrt2\), where
\[
H(A,B)=(A-B)\int_0^1 f(tA+(1-t)B)\,dt .
\]

Here is how the finite check bounds **every** chord, rather than sampling endpoints. By symmetry it suffices to take endpoints on the faces \(A_0=0,\ B_1=0\). For \(q=18\), the scalar integral in \(H\) expands as
\[
\frac{10^{-4}}{q+1}\sum_{k=0}^q
\sum_{\substack{|\alpha|=k,\ \alpha_0=0\\|\beta|=q-k,\ \beta_1=0}}
w_{\operatorname{sort}(\alpha+\beta)} B^k_\alpha(A)B^{q-k}_\beta(B).
\]
The factor \(1/(q+1)\) is the integral of \(\binom qk t^k(1-t)^{q-k}\). Turn 9 elevated the terms to a common bidegree, multiplied by \(A-B\), then elevated to bidegree \((34,34)\). In each face variable the degree-elevation rule is \(c'_\gamma=\sum_j(\gamma_j/n)c_{\gamma-e_j}\); multiplication by coordinate \(j\) uses only the \(j\)-th summand. With common denominator \(10000(19)(34!)^2\), the integer check bounded the largest squared norm of all **396,900** vector coefficients by
\[
1999948507/10^9 < 2.
\]
The product Bernstein basis is nonnegative and sums to one. Hence every value of \(H\) is a convex combination of those vectors, and every chord integral is at most one.

Fubini along a cylinder axis now gives \(\int_{T\cap C}\rho\le\operatorname{area}(B)\) for its base \(B\). Summing over any cover bounds its cost below by \(\int_T\rho\). All degree-18 tetrahedral Bernstein basis functions have the same integral, so the exact mass is
\[
\frac{\int_T\rho}{h}
=\frac{2\sum_{|\alpha|=18}w_{\operatorname{sort}(\alpha)}}
{3\cdot10000\binom{21}{3}}
=\frac{2254031}{2493750}.
\]

**Exact mesh optima.** In each row, whole closed cells must be assigned to axes; cells sharing an axis are charged the area of their projected **union**.

| Subdivision | Allowed axes | Optimum |
|---|---|---:|
| 8 Freudenthal tetrahedra | All axes | \(h\) |
| 104 symmetric tetrahedral cells | 13 symmetry classes, primitive integer directions through coordinate bound 3 | \(h\) |
| 848 symmetric tetrahedral cells | 22 symmetry classes, primitive integer directions through coordinate bound 4 | \(h\) |

For the first row, Turn 6 checked that **every** subset of \(k\) cells projects to area at least \(kh/8\) in every direction. It enumerated 44 convex cell clusters and 1,767 nonempty packings. On a cone of directions it added cluster shadows only when separators certified pairwise disjoint projected interiors. Each cluster’s brightness numerator is a sum of absolute linear forms from its facets. Choosing a sign for each form gives a linear minorant. If that minorant exceeds the required multiple of \(\|d\|\) at all three generating rays, the triangle inequality extends the bound throughout the cone. Of 24 initial cones covering projective direction space, 16 passed immediately and the remaining eight passed on all 32 children. For the other rows, exact rational polygon overlays gave atoms; integer flows routed cell weights totaling \(h\) to atoms without exceeding their rounded-down area capacities, separately for every direction class. Thus the weight of every assigned subset was payable by its projected union. The two-cylinder split above supplies the matching upper bounds.

**What remains.** Nested mesh optima with vanishing mesh and nested dense direction nets do decrease to \(S_*\). Each assignment is a genuine cover, and refinement preserves an assignment. Conversely, enlarge the bases of any finite cover to relatively open planar sets with arbitrarily small extra total area. Their cylinder preimages give an open cover of \(T\); a Lebesgue number lets each sufficiently small closed cell fit in one member. Each axis’s assigned union is compact, so its shadow has positive clearance inside the enlarged base. Rotating that axis and base together to a sufficiently close net direction preserves containment. This proves convergence, but finitely many exact mesh optima do not give a lower bound on the limit.

There is also a specific obstruction to closing the gap with a **single global polynomial density**. Equality of its mass with \(h\) would force its chord integral to be one almost everywhere over the lower cylinder’s base, since that cover already costs exactly \(h\). Fix the two barycentric coordinates \(s,t\) opposite its axis edge. For a polynomial \(f\) the chord integral is the polynomial
\[
J(s,t)=\int_0^{1-s-t} f(v,1-s-t-v,s,t)\,dv.
\]
It would equal one almost everywhere on the open triangle \(s,t>0,\ s+t<1/2\), hence identically. But \(J=0\) at \(s+t=1\). Thus increasing the polynomial degree can improve a lower bound, but no finite degree can attain equality by this method. No subthreshold assignment or lower bound uniform at the threshold was obtained.
