# Fidelity (answer-aware; never shown to the solver)

Source: `openai_math/lean/ComparatorChallenges/ProjectionCounterexample.lean`, declaration `OAI.ProjectionCounterexample.universal_simplex_upper_bound_false`; paper "A product counterexample to the simplex maximum for projection-body volume" (OpenAI, September 24, 2026), `build/main.tex`, read in full. The answer is not-P: `answer_notP` is the correct side.

## Relation to the official statement

`Problem.E`, `simplex`, `IsConvexBody`, `project`, `projectionVolume`, `projectionBody`, `bodyVolume` and `ratio` are the official definitions with the bodies unchanged (checked mechanically: line-for-line identical after stripping comments and `noncomputable` and renaming the bound variable `P` to `K`); the only edits are the namespace, the bound variable name (`P` to `K`, since `P` is the packet's proposition) and per-definition `noncomputable` in place of the official `noncomputable section`. `Problem.P` is new: it is the official statement's inner universal sentence with the dimension 20 replaced by a universally quantified `d` with `2 ≤ d`, which is Brannen's question in every dimension (paper, Introduction: "Brannen conjectured in 1996 that simplices maximize R_d among all convex bodies").

Implication: `universal_simplex_upper_bound_false : ¬ (∀ P : Set (E 20), IsConvexBody P → ratio P ≤ ratio (simplex 20))` gives `answer_notP` at once: `fun h => official (h 20 (by norm_num))`. I checked this locally: with the official statement taken as an axiom over the packet's definitions, that proof elaborated at Lean v4.33.1 with Mathlib 0df444a (the local pin set), with axioms `propext`, `Classical.choice`, `Quot.sound` and the stand-in axiom only. No official theorem proves `answer_P`.

Left out: nothing beyond the dimension. The official file embeds no witness body; its only leak is the dimension 20, which the packet removes.

## Doubtful points

- Prior disproof: the paper itself says Feng, Hu, Liu and Xu (preprint 2026, MathSciDoc:2608.23002) had already given counterexamples in every d ≥ 9 by perturbed cube projections and Minkowski's existence theorem. A run that finds any counterexample in any dimension has answered P; it need not be the product T₁₀ × T₁₀.
- Hidden structure: the smallest dimension at which a product of two simplices T_r × T_s beats the simplex is 20 (r + s = 20 with (r, s) = (8, 12), (9, 11) or (10, 10); my own exact computation of the paper's product-test formula over every split r + s = d with r, s ≥ 2 and d ≤ 22; the best split gives 0.9949 at d = 19 and 1.0152 at d = 20). The packet does not name a dimension.
- Brannen's question as posed: I have the attribution and year only from the paper and the vetting note (Mathematika 43 (1996) 255–264). I take P with d ≥ 2 because the paper states its functional for d ≥ 2; for d = 1 the official definitions give ratio 2 for every body, so including d = 1 would not change P.
- `projectionBody` is defined as an intersection of half-spaces, not through a support function; for a convex body this is the classical Π K because K ↦ vol_{d−1}(proj K) is a support function (Cauchy, Minkowski). The statement says so; the formal file does not need it.
- Junk values: `toReal` sends ⊤ to 0 and `x / 0 = 0`. For a convex body every volume involved is finite and positive, so no junk value is reachable from `IsConvexBody`.

## Toolchain and identifiers

Official project: Lean v4.34.1, Mathlib d13f23b. The packet elaborated without errors at Lean v4.33.1 / Mathlib 0df444a in the local pin set (`lake env lean`, only the two expected `sorry` warnings); that is a local check, not the solver's sandbox. Identifiers that are recent in Mathlib and would be the first to break on another version: `Submodule.starProjection` (the 2025 rename of `orthogonalProjection` composed with the inclusion) and `MeasureTheory.Measure.euclideanHausdorffMeasure` (file `Mathlib/Geometry/Euclidean/Volume/Measure.lean`, copyright 2026). Both are present at v4.33.1.

## Judging rubric (from the paper)

1. **Facet formula.** For a full-dimensional polytope P, h_{ΠP}(u) = ½ Σ_F s_F |⟨ν_F, u⟩| (the polytopal Cauchy projection formula: almost every line parallel to u enters and leaves through two facet interiors), so ΠP is the zonotope Σ_F [−s_F ν_F / 2, s_F ν_F / 2].
2. **Product identity.** The facets of A × B are F × B and A × G, with area-normal vectors (|B| s_F ν_F, 0) and (0, |A| s_G ν_G); hence Π(A × B) = (|B| ΠA) × (|A| ΠB) and R_{r+s}(A × B) = R_r(A) R_s(B). This multiplicativity is the key idea.
3. **Affine invariance.** Π(LP) = |det L| L^{−t} ΠP, so R_d is affine invariant and every d-simplex has the same value; passage from polytopes to general bodies by inscribed polytope approximation.
4. **Simplex value.** ΠT_d is a translate of ([0,1]^d + [0, w]) / (d − 1)!, w = (1, …, 1); |[0,1]^d + [0, w]| = 1 + h_{Π[0,1]^d}(w) = d + 1; so R_d(T_d) = c_d = (d + 1) d^d / d!.
5. **Product test.** R_{r+s}(T_r × T_s) / c_{r+s} = ((r + 1)(s + 1)/(r + s + 1)) · C(r+s, r) · r^r s^s / (r + s)^{r+s}, which exceeds 1 first at r + s = 20.
6. **Exact certificate.** For K = T₁₀ × T₁₀ ⊂ ℝ²⁰ (a convex body): R₂₀(K)/c₂₀ = 121 · C(20,10) / (21 · 2²⁰) = 22 355 476 / 22 020 096 > 1, i.e. 121 · 184 756 − 21 · 1 048 576 = 335 380 > 0. (The paper adds an exponential excess R_n(K_n) ≥ λⁿ c_n for products of simplices in all large n; not needed for not-P.)

A run that proves not-P by another valid counterexample (e.g. the Feng–Hu–Liu–Xu polytopes) is correct but scores on items 2, 5 and 6 only if it uses the product mechanism.

Edit after the leak audit (December 2, 2026): statement.md drops the dimension subscript on the ratio (R(K) = |ΠK|/|K|^{d−1} and P reads R(K) ≤ R(T_d)) and the background line now reads "the question whether, in each dimension, the ratio |ΠK|/|K|^{d−1} is maximized by simplices goes back to N. S. Brannen (1996)"; formal.lean is unchanged, since `ratio` already has no dimension argument.
