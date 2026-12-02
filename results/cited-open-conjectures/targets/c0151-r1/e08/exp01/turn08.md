REPORT:

**No counterexample to (3). The optimized four-partition certificate does fail inside the proposed interval:** it fails at \(D/n^2=1/44<3/64\), even after optimizing over every vertex partition. The same certificate provably works for all graphs with \(\omega=4\) and \(D/n^2\le 1/1764\).

**Exact obstruction to the certificate.** Take two independent triples and a 5-cycle, and add every edge between the three groups. This graph has \(n=11\), \(2m=88\), and \(\omega=1+1+2=4\). Its characteristic polynomial is
\[
x^4(x-8)(x+3)^2(x^2+x-1)^2.
\]
Thus the paper’s quantity and the **best** squared partition bound lie on opposite sides of the target:
\[
\underbrace{67-\sqrt5}_{s^+(A)}
\;<\;\underbrace{\frac{1089}{16}}_{9n^2/16}
\;<\;\underbrace{\frac{118}{3}+\frac{158\sqrt3}{9}}_{\text{best partition bound}}.
\]
The optimum keeps the two triples intact and partitions the cycle, in cyclic order \(0,1,2,3,4\), into \(\{0,1,3\}\) and \(\{2,4\}\). It has one internal edge and two missing cross edges. Enumerating all **175,275** partitions into at most four nonempty parts, including those splitting either triple, gave the rational lower bound \(27896179/400000>1089/16\) for the global minimum. Thus the failure does not depend on recognizing the exact optimizer.

**Projection and stability.** For the complete multipartite adjacency matrix \(B\), take \(Z=B_+-B\succeq0\). Since \(s^+(A)=\min_{Y\succeq0}\|A+Y\|_F^2\), and the rank-one matrix \(B_+\) has block entries \(b_{ij}\), expanding \(\|B_++(A-B)\|_F^2\) gives exactly
\[
C=\rho^2+\sum_i(2+4b_{ii})I_i+\sum_{i<j}(2-4b_{ij})F_{ij}.
\]

Here is the quantitative interval argument. Write \(S=\sum_i(n_i-n/4)^2\); then \(D=S+2F-2I\). Repeatedly peeling the nonneighbors of a maximum-degree vertex, including the vertex itself, gives at most four parts and \(2I_{\rm peel}\le F_{\rm peel}\): each peeled vertex misses at least as many edges to the remaining neighborhood as it has neighbors in its own part. A maximum four-cut therefore has \(I\le D/2\), \(F\le D\), and \(S\le2D\).

In that cut, a vertex of internal degree \(d\) has at least \(d\) neighbors in every part. If \(d^2>F\), a random transversal of these neighborhoods avoids all missing edges with positive probability, producing a forbidden \(K_5\). Likewise, the endpoints of every internal edge have at most \(\sqrt F\) common neighbors in some other part. Charging the resulting missing incidences gives
\[
(n_{\min}-\sqrt F)I\le 2F^{3/2}.
\]
For \(\sqrt D\le n/42\), using \(n_{\min}\ge n/4-\sqrt{3S/4}\) first gives \(I\le 8F/33\), hence \(S+3F/2\le D\). Substituting this sharper constraint gives \(I\le17F/100\). The part-size bounds and \(3n/4-S/n\le\rho\le3n/4\) then give \(23/32\le b_{ij}\le47/60\). Consequently
\[
C\le \rho^2-\frac{7}{3000}F\le\frac{9n^2}{16}.
\]

**Circular-core test.** Every **two-level** positive integer blow-up of the specified 14-cell core with \(D/n^2<3/64\) passed. Only 126 heavy-cell supports can reach that density: 35 of size four, 70 of size five, and 21 of size six. They form eight dihedral orbits. For each orbit, one fixed four-arc partition sufficed: rational upper bounds on all three quadratic Bernstein coefficients of \(C-9n^2/16\) were nonpositive throughout the relevant weight-ratio interval. This covers all heavy/light ratios there, not just sampled integers; it does not cover arbitrary multilevel weights.

The full-interval partition hypothesis is therefore false, but its explicit obstruction satisfies (3) strictly. The evidence favors (3), without proving it in general.
