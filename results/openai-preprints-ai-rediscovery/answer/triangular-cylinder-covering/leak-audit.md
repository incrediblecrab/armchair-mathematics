# Leak audit: half-area cylinder covering packet

## Findings

**1. "Work in $\mathbb{R}^3$" / `abbrev Space := EuclideanSpace ℝ (Fin 3)`**
- **What it could reveal:** If the literature usually poses the cylinder covering question in $\mathbb{R}^d$, fixing $d = 3$ might suggest that something dimension-specific happens there, perhaps a low-dimensional counterexample.
- **Strength:** Very weak. Bang's classical equality configuration and the usual formulation of this question are three-dimensional. The source paper's equation (1) is also in $\mathbb{R}^3$. A solver who recognizes the problem would expect $\mathbb{R}^3$, so this is not a meaningful signal.

**2. `Measure.euclideanHausdorffMeasure 2` and the "normalized so that it agrees with planar Lebesgue measure" sentence**
- **What it could reveal:** This declaration entered Mathlib in 2026. A solver who notices this learns only that the formalization is recent. That is true of nearly every packet and says nothing about recent work on the problem itself.
- **Strength:** Negligible as a leak. It is worth noting only because it can be removed at no cost. The inequality is homogeneous: both sides use the same measure, so any constant multiple of planar area gives the same proposition.

**3. Absolute form chosen over the directionwise (Bezdek–Khan) form**
- **What it could reveal:** Choosing the weaker absolute bound does not favour either side. It is harder to refute than the directionwise form and easier to prove, so it gives no directional signal.
- **Strength:** None.

**4. Finite-area and Borel requirements on bases; "finite family"**
- These are necessary for a faithful, non-trivial formalization. In particular, `finite_area` blocks the `toReal` exploit. They read as ordinary care rather than emphasis.
- **Strength:** None.

## Things checked and found clean
- `answer_P` comes before `answer_notP`, which is the standard order.
- "prove $P$ or prove not-$P$" is symmetric.
- `P` quantifies over all convex bodies, so no witness body appears. There is no tetrahedron, no `H`, no `K` constant and no `n`.
- No `Tri` or triangular restriction remains in any name or field.
- None of these appear: the constants 13/6000, 1/1000 or 1/2000, the cylinder count, tilts or angular sectors.
- There is no attribution, date, paper title or "conjecture" wording.
- Declaration names (`shadowArea`, `minShadowArea`, `Cylinder`, `carrier`, `Covers`, `totalArea`) are generic.
- The folder slug `triangular-cylinder-covering` is not visible to the solver.

VERDICT: not-leaky

## Optional hardening edits (none required)
- **Remove the 2026 dependency and the normalization sentence.** Replace `Measure.euclideanHausdorffMeasure 2` with `μH[2]` in `area` and `finite_area`. In the STATEMENT, change "normalized so that it agrees with planar Lebesgue measure on planes" to "the 2-dimensional Hausdorff measure on $\mathbb{R}^3$ (any fixed normalization; the inequality is scale-invariant)". Update the conventions line to match.
  - This is valid because $\mu H[2]$ is isometry-invariant and equals a fixed constant times planar Lebesgue measure on every plane. Both sides of the inequality scale by that same constant.
  - The derivation of not-P in the answer notes then needs one extra scaling step. Alternatively, keep `euclideanHausdorffMeasure`, since the leak is negligible.
- **Keep $\mathbb{R}^3$.** Generalizing to $\mathbb{R}^d$ would change the proposition, and the restriction matches how the problem is usually stated.
