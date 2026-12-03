# Question

Work in $\mathbb{R}^3$ with the Euclidean inner product. A *convex body* is a compact convex set $K \subset \mathbb{R}^3$ with nonempty interior. *Area* means the $2$-dimensional Hausdorff measure on $\mathbb{R}^3$, normalized so that it agrees with planar Lebesgue measure on planes.

For a unit vector $u$, the orthogonal projection onto the plane $u^\perp$ is $\pi_u(z) = z - \langle u, z \rangle u$. The *minimum projection area* of $K$ is
$$A_{\min}(K) = \inf_{\|u\| = 1} \operatorname{area}(\pi_u K).$$

A *cylinder* is a set $B + \mathbb{R}u = \{\, b + r u : b \in B,\ r \in \mathbb{R} \,\}$, where $u$ is a unit vector (the axis) and the base $B \subseteq u^\perp$ is a Borel set of finite area. A finite family of cylinders $B_1 + \mathbb{R}u_1, \dots, B_m + \mathbb{R}u_m$ *covers* $K$ if $K \subseteq \bigcup_{i=1}^m (B_i + \mathbb{R}u_i)$.

Let $P$ be the proposition: for every convex body $K \subset \mathbb{R}^3$ and every finite family of cylinders covering $K$,
$$\sum_{i=1}^m \operatorname{area}(B_i) \ \ge\ \tfrac12 A_{\min}(K).$$

Decide whether $P$ holds: prove $P$ or prove not-$P$.

Conventions are those of the formal file: $\mathbb{R}^3$ is `EuclideanSpace ℝ (Fin 3)`; area is `Measure.euclideanHausdorffMeasure 2` converted to a real with `ENNReal.toReal`; $A_{\min}(K)$ is the `sInf` of the set of projection areas over unit vectors; a cylinder is a `Problem.Cylinder` (unit axis, base orthogonal to the axis, `MeasurableSet` base, base area not `⊤`); the family is indexed by `Fin m` for some `m : ℕ`.
