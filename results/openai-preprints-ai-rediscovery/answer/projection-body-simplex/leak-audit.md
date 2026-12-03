# Leak audit: projection-body ratio packet (Brannen's question)

## Checked and clean

- **Settled or recent work.** Nothing signals it. The background cites only Brannen (1996). It says nothing like "remained open until", "recently" or "it is now known", and gives no later citations. Every "decide" packet implies the question has an answer; that is inherent to the format, not a leak.
- **Direction.** P is the conjecture's own side, so stating it first in "prove P or prove not-P" and listing `answer_P` before `answer_notP` is the neutral default. The background says "asked whether" rather than "conjectured that" or "disproved", which is neutral and slightly better than the paper's "conjectured". No hedge such as "in all dimensions?" is emphasized.
- **Dimension.** The official file's only leak, the dimension 20, is removed. Quantifying over all d ≥ 2 is the natural form of the question and points to no particular dimension. Including d = 2, where the answer is classically positive, does not tip the balance.
- **Declaration names.** `simplex`, `IsConvexBody`, `project`, `projectionVolume`, `projectionBody`, `bodyVolume`, `ratio`, `P`, `answer_P` and `answer_notP` are all neutral. Nothing is called "counterexample", "product", "prod", "witness" or "zonotope". The formal file defines no product bodies, cartesian embeddings, facets, zonotopes or approximation lemmas.
- **Definitions.** The half-space definition of ΠK and the support-function remark are standard and needed for fidelity. They do not hint at the facet or zonotope formula. The Hausdorff normalization, `toReal` and the natural-number exponent are pure conventions.
- **Who settled it.** There is no mention of OpenAI, of Feng–Hu–Liu–Xu, or of 2026.

## Suspicious items (all weak)

1. **"R_d(K) = |ΠK| / |K|^{d−1}" and "simplices maximize R_d among convex bodies".**
   - This reproduces the paper's notation and near-verbatim phrasing ("simplices maximize R_d among all convex bodies"). That is a fingerprint of the source, though not of the answer.
   - The explicit dimension subscript on R is also unusual, since d is already determined by K and the Lean `ratio` has no d argument. A notation that invites comparing R across dimensions faintly points toward the key idea, the multiplicativity R_{r+s}(A×B) = R_r(A)·R_s(B).
   - Strength: weak.

2. **"T_d = conv(0, e_1, …, e_d), the standard simplex", using the corner simplex rather than "any simplex" or the regular simplex.**
   - The corner simplex is the one used in the rubric's computation of ΠT_d and in the products T_r × T_s, so it slightly eases the intended route.
   - However, it is the obvious choice in Lean and is inherited from the official file. The statement says nothing about products or affine invariance.
   - Strength: very weak. No edit is strictly needed.

3. **Universal quantifier over d inside P.**
   - This makes a single counterexample in any dimension sufficient. That is faithful to Brannen's question as posed in every dimension, so it is not a leak.
   - I mention it only because a solver might reason that a uniform-in-d positive proof would be a major theorem. That reasoning applies to any statement of the conjecture.
   - Strength: negligible.

## Verdict

VERDICT: minor

## Minimal edits

1. Drop the dimension subscript on the ratio. Write "Define R(K) = |ΠK| / |K|^{d−1}" and "R(K) ≤ R(T_d)" in the statement and in P.
2. Rephrase the background so it does not echo the paper. For example: "Background: the question whether, in each dimension, the ratio |ΠK|/|K|^{d−1} is maximized by simplices goes back to N. S. Brannen (1996)."
3. Optional: add a short neutral clause "(any simplex gives the same value, by affine invariance)". This would make T_d look like a convenience rather than a deliberate choice. Note that it also hands the solver the affine-invariance fact, so omitting it is equally acceptable.
