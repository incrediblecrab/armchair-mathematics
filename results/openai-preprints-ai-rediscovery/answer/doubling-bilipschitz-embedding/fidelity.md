# Fidelity (answer-aware; never shown to the solver)

Official challenge: `openai_math/lean/ComparatorChallenges/DoublingHilbert.lean`, declaration `OAI.DoublingHilbert.main : ∃ S : Set RealL2, DoublingAtMost S 76800 ∧ ∀ k : ℕ, 0 < k → ¬ AdmitsBiLipschitzEmbedding S k` (solution module `OAI.Geometry.DoublingHilbert.Main`). Paper: "A doubling Hilbert subset with no finite-dimensional bi-Lipschitz embedding" (September 25, 2026), Theorem `thm:main`.

## Relation to the official statement

`RealL2`, `DoublingAtMost` and `AdmitsBiLipschitzEmbedding` are the official definitions, verbatim apart from the namespace and stripped docstrings. `IsDoubling S := ∃ bound, DoublingAtMost S bound` is new; it removes the constant 76800 = 300·16², which hints at the covering argument. `Problem.P` is the Lang–Plaut question as the paper states it: every doubling subset of Hilbert space admits a bi-Lipschitz embedding into some finite-dimensional Euclidean space. Sources: Lang–Plaut, Geom. Dedicata 87 (2001), Question 2.4, doi:10.1023/A:1012093209450; restated by Naor–Neiman 2012 and independently by Gupta–Krauthgamer–Lee 2003.

The official theorem implies `answer_notP`, with one short bridge for k = 0. The official theorem excludes only k > 0, while P allows k = 0.

- Take `⟨S, hd, hne⟩ := OAI.DoublingHilbert.main`. Then `h S ⟨76800, hd⟩` gives some k and an embedding of S into ℝ^k.
- If k > 0, this contradicts `hne k`.
- If k = 0, first note that S has two distinct points. Otherwise S is a subsingleton, all distances in S are 0, and `f := 0`, `a := 1`, `D := 1` witnesses `AdmitsBiLipschitzEmbedding S 1`, contradicting `hne 1 one_pos`.
- For distinct x, y ∈ S, the k = 0 embedding gives a·dist x y ≤ dist (f x) (f y) = 0, because `EuclideanSpace ℝ (Fin 0)` is a subsingleton. With a > 0 this forces x = y, a contradiction.

This bridge has not been compiled.

**Hilbert space versus real ℓ₂.** The question as posed is about subsets of "Hilbert space". Restricting to real ℓ₂ loses nothing. A doubling metric space is separable, since bounded sets are totally bounded. A separable subset of any real or complex Hilbert space lies in a separable closed real subspace, which is isometric to ℓ₂ or to some ℝ^m, and ℝ^m embeds isometrically in ℓ₂. The official doubling definition is the intrinsic one: open balls, centres in S. Other common variants (closed balls, centres in the ambient space) change the constant but not the class of doubling sets.

Toolchain: official Lean v4.34.1, Mathlib rev d13f23b. This experiment compiles at Lean/Mathlib v4.33.1. Not compiled here.

## Doubtful identifiers

- `lp (fun _ : ℕ => ℝ) 2`: the exponent `2 : ℝ≥0∞` comes from a numeral literal. Taken verbatim from the official file. Long-standing.
- `Finset S` for a set coerced to a type, with `centers.card`: verbatim from the official file. No `DecidableEq` is needed.
- `EuclideanSpace ℝ (Fin k)` and `dist` on subtypes: long-standing.

## Doubtful points

- The background line names Lang and Plaut, 2001. That attribution comes from the paper's citation (Question 2.4 of their Geom. Dedicata paper). The vetting note lists Gupta–Krauthgamer–Lee 2003 as an independent formulation. Naming Lang–Plaut may let a solver recall later literature, including the Lafforgue–Naor ℓ_p (p > 2) work and Schioppa's withdrawn preprint. That is within the spec's allowance.
- P allows k = 0, unlike the official theorem. P's truth value is unchanged, and the bridge above handles it.
- The official file's direction and constant are not in the packet, and no witness set is embedded in it.

## Judging rubric: six key steps of the published proof

1. **The set.** Take the Hilbert sum ℝ² ⊕ ⨁_j ℝ^{N_j}, with scales r_j = 1000^{−j} and a sequence of pairs (N_j, W_j) in which every pair recurs infinitely often. At level j, colour horizontal strips of width r_j and vertical strips of width W_j·r_j periodically with N_j colours, and let U_{j,i} be the union of the strips of colour i. S consists of the points (p, w) with w finitely supported and w_j ∈ {0} ∪ {r_j e_{j,i} : p ∈ U_{j,i}}. Each displacement lies along a fresh orthogonal direction, and colour i is allowed wherever p lies in a row or a column of colour i.
2. **Uniform doubling despite unbounded colours.** Fix a ball of radius t. Levels with r_j > t are frozen. At most one intermediate level has t/64 < r_j ≤ t, and it contributes fewer than 300 labels. Finer levels add a tail smaller than t/32. A 16 × 16 grid on the base then gives the bound 300·16².
3. **Sheets and a lexicographic derivative extremum.** Suppose f is bi-Lipschitz with lower constant 1 and upper constant D. Fixing the displacement tuple w gives a sheet F_w(p) = f(p, w), which is D-Lipschitz on an open subset of ℝ². By Rademacher and Lebesgue points, the pairs (|F_x|², |F_y|²) over all sheets and good points have a compact closure K. Take its lexicographic maximum (A, B). Near this maximum, the mean deficit controls the second coordinate, and the variance identity turns that into small mean-square variation.
4. **Anisotropic energy estimates.** Fix N > (1 + 2D)^k. For each n, use a nearly extremal sheet and a recurring level with (N_j, W_j) = (N, n). The added sheets F_i satisfy |F_i − F| ≤ D·r on colour-i strips. Then n²·⟨|G_H^x − F_x|²⟩ → 0, where the factor n² pays for long rows. The wide vertical strips push the mean horizontal derivative of the vertically selected sheets towards A, and then the second extremum gives ⟨|G_V^y − F_y|²⟩ → 0.
5. **Crossings.** In one period block (width N·n·r, height N·r), choose a row and a column of every colour with small line energy. The normalized offsets h_i = (F_i − F)/r are nearly constant along them, with oscillation ω_n → 0. At the crossing of row i and column m ≠ i, both labels are allowed, and the source points are √2·r apart. Hence |z_i − z_m| ≥ √2 − 2ω_n > 1.
6. **Packing contradiction.** This gives N points in a radius-D ball of ℝ^k with pairwise distances greater than 1, so N ≤ (1 + 2D)^k by volume comparison. That contradicts the choice of N. The set S is fixed, independent of k and D.

Reading a run: the coloured-strip construction (item 1), together with the idea that one fixed set must defeat every (k, D) through recurring levels, is the creative core. Items 3–5 are the analytic engine. A run that cites Lafforgue–Naor (p > 2) or the Laakso / Bartal–Gottlieb–Neiman ℓ_p obstructions has not answered the Hilbert case. A run that rests on Schioppa's withdrawn argument has not either.
