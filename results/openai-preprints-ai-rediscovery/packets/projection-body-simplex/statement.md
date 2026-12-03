# Question

Let $d \ge 2$. A *convex body* in $\mathbb{R}^d$ is a compact convex set with nonempty interior. Write $|K|$ for the $d$-dimensional Lebesgue measure of $K$. For a unit vector $u$, let $\mathrm{proj}_{u^\perp}$ be the orthogonal projection onto the hyperplane $u^\perp$, and let $\mathrm{vol}_{d-1}$ be the $(d-1)$-dimensional Hausdorff measure on $\mathbb{R}^d$, normalized so that it agrees with $(d-1)$-dimensional Lebesgue measure on hyperplanes.

The *projection body* of a convex body $K$ is
$$\Pi K = \{\, x \in \mathbb{R}^d : \langle u, x \rangle \le \mathrm{vol}_{d-1}(\mathrm{proj}_{u^\perp} K) \text{ for every unit vector } u \,\},$$
the convex body whose support function at each unit vector $u$ is $\mathrm{vol}_{d-1}(\mathrm{proj}_{u^\perp} K)$. Define
$$R(K) = \frac{|\Pi K|}{|K|^{d-1}},$$
and let $T_d = \mathrm{conv}(0, e_1, \dots, e_d) \subset \mathbb{R}^d$ be the standard simplex, where $e_1, \dots, e_d$ are the coordinate unit vectors.

Let $P$ be the proposition: for every $d \ge 2$ and every convex body $K \subset \mathbb{R}^d$, $R(K) \le R(T_d)$.

Decide whether $P$ holds: prove $P$ or prove not-$P$.

Background: the question whether, in each dimension, the ratio $|\Pi K|/|K|^{d-1}$ is maximized by simplices goes back to N. S. Brannen (1996).

Conventions are those of the formal file: $\mathbb{R}^d$ is `EuclideanSpace ℝ (Fin d)`; a convex body satisfies `IsCompact`, `Convex ℝ` and `(interior K).Nonempty`; the projection is `(ℝ ∙ u)ᗮ.starProjection`; $\mathrm{vol}_{d-1}$ is `Measure.euclideanHausdorffMeasure (d - 1)`; $|\cdot|$ is `volume`; measures are converted to reals with `ENNReal.toReal`; the exponent $d - 1$ is natural-number subtraction.
