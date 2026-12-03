# Fidelity (answer-aware; never shown to the solver)

Official challenge: `openai_math/lean/ComparatorChallenges/AbhyankarSathaye.lean`, declaration `OAI.AbhyankarSathaye.exists_noncoordinate_polynomial (n : ℕ) (hn : 4 ≤ n) : ∃ F : MvPolynomial (Fin n) ℂ, Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ) ∧ ¬ ∃ (equiv : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (index : Fin n), equiv (MvPolynomial.X index) = F` (solution module `OAI.AlgebraicGeometry.AbhyankarSathaye.Counterexample`). Paper: "An explicit noncoordinate polynomial with affine three-space zero fibre" (September 24, 2026), Corollary `cor:dimension`; the case n = 4 is Theorem `thm:main`.

## Relation to the official statement

The official file has no named definitions. `Problem.QuotientIsPolynomialRing n F` is the official first conjunct verbatim, and `Problem.IsCoordinate n F` is the existential under the official `¬`, verbatim except that the bound names `equiv` and `index` are renamed to `φ` and `i`.

The official theorem implies `answer_notP` immediately. Given `h : P`, take `⟨F, hq, hnc⟩ := OAI.AbhyankarSathaye.exists_noncoordinate_polynomial 4 le_rfl` and conclude `hnc (h 4 (by norm_num) F hq)`. P ranges over every n ≥ 1, which only strengthens it, so the official theorem at n = 4 refutes it. Any n ≥ 4 works; the official theorem gives the negation at every such n, which is stronger than `¬ P`.

The paper's question (introduction) is the same implication: `C[z_1..z_n]/(f) ≅ C^[n-1]` as ℂ-algebras implies `f` is a coordinate. The paper explicitly does not address n = 3. That is the classical open case. n = 2 is the Abhyankar–Moh–Suzuki theorem.

Toolchain: official Lean v4.34.1, Mathlib rev d13f23b (from `openai_math/lean/lake-manifest.json`). This experiment compiles at Lean/Mathlib v4.33.1. Not compiled here.

## Doubtful identifiers

- `MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}` with the ℂ-algebra instance `Ideal.Quotient.algebra`, and `≃ₐ[ℂ]`. These are the same expressions as the official file and are long-standing. Low risk.
- `Fin (n - 1)` uses natural-number subtraction, which is harmless for n ≥ 1.
- `MvPolynomial.X`: long-standing.

## Doubtful points

- The restriction to n ≥ 4 follows the task and the official result, but it is a hint. A solver who knows that the classical question is open from n = 3 may read the threshold as a signal that something specific happens from n = 4. Stating P for n = 4 alone would carry the same hint.
- `statement.md` gives no background or poser. The source names the conjecture but gives no source by Abhyankar and no year, so the attribution was left out under the spec's "only if you are sure" rule.
- "Zero fibre", "fibre" and "gradient" were kept out of `statement.md` and out of the Lean names, because they point at the obstruction.

## Judging rubric: six key steps of the published proof

1. **Cusp perturbation.** In R = ℂ[h,u,v,w], put x = u³ + hv and y = −u² + hw. Then x² + y³ is divisible by h, with quotient s = 2u³v + 3u⁴w + h(v² − 3u²w²) + h²w³, so x² + y³ = hs. Also h, x, y, s lie in the kernel of the triangular locally nilpotent derivation h∂_u − 3u²∂_v + 2u∂_w (Maubach's kernel calculation).
2. **The polynomial and the translation identity.** Put p(x,y,s) = −2s²x + 3sy² − 3s³y and F = h − p(x,y,s) − 1. With X = x + s³ and Y = y − s², one has X² + Y³ = x² + y³ − s·p(x,y,s), because the s⁶ terms cancel.
3. **Lifting lemma.** Let B be any commutative ring and let h, x, y, s ∈ B satisfy x² + y³ = hs and (h, y) = B. Then B[U,V,W]/(U³ + hV − x, −U² + hW − y, S(h,U,V,W) − s) ≅ B[T]. The proof substitutes G = V + UW, which turns one relation linear: hG − yU = x. Two compatible equations hW = a and y²W = b remain, with y²a − hb = 0. A Bézout identity rh + qy² = 1 gives the solution W₀ = ra + qb. Finally U = hT − βx and G = yT + αx, so T = αU + β(V + UW).
4. **The zero fibre is ℂ³.** The auxiliary algebra B = ℂ[h,x,y,s]/(h − 1 − p, x² + y³ − sh) is isomorphic to ℂ[X,Y] via s = X² + Y³. In B the ideal (h, y) is the unit ideal: modulo (h, y) one gets x² = 0 and 1 = 2s²x. There is an explicit certificate with α = 1 + 2s²x + 4s⁵. Eliminating x, y, s gives R/(F) ≅ B[T] ≅ ℂ[X,Y,T].
5. **Critical point on another fibre.** In R there is the ambient identity X² + Y³ = s(1 + F). Take P = (h,u,v,w) = (2, 0, −1/2, 1/2). There x = −1, y = 1, s = 1, X = Y = 0 and F = −1, and differentiating the identity gives ∇F(P) = 0.
6. **Not a coordinate, in every n ≥ 4.** A coordinate has a nowhere-vanishing gradient, because the Jacobian of a polynomial automorphism is invertible at every point (the Shpilrain–Yu critical-point obstruction). So F is not a coordinate. For n > 4, view F in R[z₅, …, z_n]: the quotient is ℂ^[n−1] and (P, 0, …, 0) is still a critical point.

Reading a run: items 3–5 are the core. Any explicit F with R/(F) ≅ ℂ^[n−1] and a critical point anywhere solves the problem by item 6. A run that proves the quotient is polynomial but not the noncoordinate property, or the reverse, has done half the job.

Edit after the leak audit (December 2, 2026): the range of n in `Problem.P` and in statement.md widened from n ≥ 4 to n ≥ 1 (`1 ≤ n` in the formal file; not n ≥ 0, where F = 0 would make P trivially false), so no dimension is singled out; the derivation of `answer_notP` now uses `(by norm_num)` for `1 ≤ 4`, the sentence restricting P to the official dimensions was dropped, and the first doubtful point (the n ≥ 4 hint) is superseded.
