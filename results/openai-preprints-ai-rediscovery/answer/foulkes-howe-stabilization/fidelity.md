# Fidelity (answer-aware; never shown to the solver)

Official challenge: `openai_math/lean/ComparatorChallenges/FoulkesHowe.lean`, declaration `OAI.Problem346.canonical_foulkes_howe_surjective` (solution module `OAI.RepresentationTheory.FoulkesHowe.Stabilization`). Paper: `Quadratic-Stabilization-of-the-Canonical-Foulkes-Howe-Map-September-25-2026`, Theorem 1.

`Problem.symMonomialRaw`, `symPowSubmodule`, `SymPow`, `symMonomial` are the official definitions verbatim apart from the namespace and `noncomputable def` in place of the official `noncomputable section`. `Problem.canonicalFormula` is the official `foulkesFormula` and `Problem.IsCanonicalMap` is the official `IsFoulkesMap`, renamed only. `open scoped BigOperators` is dropped, since `∑`/`∏` notation is global in current Mathlib. The official conclusion (existence, surjectivity and uniqueness of the canonical map) is kept verbatim. Only the threshold changes: the official `a * (a - 1) ≤ b` becomes the existential polynomial threshold `a ^ k + k ≤ b`.

## How the official theorem gives answer_P

`answer_P` follows directly with `k = 2`. For `2 ≤ a` and `a ^ 2 + 2 ≤ b` we have `a * (a - 1) ≤ a ^ 2 ≤ b` (natural-number subtraction), so the official theorem applies at the same `V`, `a`, `b` and gives exactly the conclusion of `P`. The official theorem is universe-polymorphic in `V : Type u`, so it gives `P.{u}` for every `u`. No witness is involved, because the result is a bound.

## What was posed, and the gap from it

The paper and the vetting note cite Landsberg, Annali dell'Università di Ferrara 61 (2015), Problem 7.19, as a "request for a polynomial bound". I read arXiv:1305.7387, the version served on December 2, 2026. There the request is **Problem 7.18**: "Improve Brion's bound to say, a polynomial bound in n when n = w." Here d = b, n = a, w = dim V, and h_{d,n}: S^d(S^n W) → S^n(S^d W). Problem 7.19 in that version is an unrelated question about normalizations of orbit closures. The published version may number it differently; I did not check it. So Landsberg's literal question fixes dim V = a.

`P` follows the brief and quantifies over every finite-dimensional V. That is the dimension-independent form the paper proves.

- **Equivalence.** I believe the two forms are equivalent, but only half of that is sourced:
  - Downward, sourced: Landsberg's Exercise 7.8 in the same source says surjectivity at dim m implies surjectivity at every dim k < m.
  - Upward, unchecked: every GL(V)-isotypic component of Sym^a(Sym^b V) should have a partition of length at most a, which would make surjectivity at dim V = a give surjectivity in every larger dimension. That is my own reasoning, not from anything I read.

  The formal implication official ⇒ P needs neither half, since it holds for either form of P.
- **Alternative.** If the literal form is preferred, replace the binder with `∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (a b : ℕ), Module.finrank ℂ V = a → 2 ≤ a → …`. The official theorem still implies it immediately.

`2 ≤ a` is kept as in the official theorem. With `1 ≤ a`, the case a = 1 (the identity map) is not covered by the official statement and would be a small gap. The statement gives no attribution because of this numbering and dimension uncertainty.

## Doubtful identifiers (official toolchain is Lean v4.34.1 at Mathlib rev d13f23b; this experiment uses v4.33.1)

- `SymmetricAlgebra` and `SymmetricAlgebra.ι ℂ V`: a recent Mathlib addition (2025). A read-only grep of the local v4.33.1 Mathlib pin (0df444a) finds `abbrev SymmetricAlgebra` and `def ι : M →ₗ[R] SymmetricAlgebra R M`, with R and M explicit, in `Mathlib/LinearAlgebra/SymmetricAlgebra/Basic.lean`. So the name and signature are present; the file is still uncompiled.
- `abbrev SymPow … := ↥(symPowSubmodule n V)`: relies on the `Submodule` `AddCommGroup`/`Module` instances being found through the abbrev when it is nested (`SymPow b (SymPow a V)`). The official file does the same.
- `noncomputable def` on each definition, instead of the official `noncomputable section`. If any of them is in fact computable, Lean v4 accepts the marker anyway.
- `Fintype (Fin b → Equiv.Perm (Fin a))` under `classical`: as in the official file.

## Judging rubric (key steps of the published proof)

1. **Annihilator criterion.** Pure powers u^a span Sym^a V (polarization). So the image of μ is spanned by the tensors P^{⊗a} with P a product of b vectors. μ is surjective iff every symmetric a-linear form T on Sym^b V with T(P,…,P) = 0 for all products P of b vectors is zero.
2. **Differential injectivity lemma.** D_{Y,U} = Σ_k Y_k ∂/∂U_k is injective on polynomials of U-degree p and Y-degree q with p > q, with any extra variables present. Proof: the Fischer (apolar) inner product, adjoint E = D_{U,Y}, the commutator ED − DE = N_U − N_Y, hence ‖Dh‖² − ‖Eh‖² = (p − q)‖h‖².
3. **Binary splitting step.** Induct on a with r = a − 1 and m = b − r, so m ≥ r² when b ≥ a(a − 1). X^r + cY^r splits into linear factors over ℂ, so (x^r + c t^r)Q is a product of b vectors for every product Q of m vectors. The coefficient of c gives T(x^rQ, …, x^rQ, t^rQ) = 0.
4. **Freeing the last slot.** Apply D_{y_1,t}, …, D_{y_m,t} to H_x = T(x^rQ, …, x^rQ, t^b) to reach the identity of step 3. The degree condition b − i + 1 > r holds before each operator, so H_x = 0.
5. **Induction on slots.** S_{x,t}(Q_1, …, Q_r) = T(x^rQ_1, …, x^rQ_r, t^b) is a symmetric r-linear form on Sym^m V whose diagonal vanishes on products. Since m ≥ r(r − 1), the inductive hypothesis gives T(x^rQ_1, …, x^rQ_r, t^b) = 0 for independent Q_i.
6. **Removing the common power.** Apply D_{x,v_i}^r for i = 1, …, r to f = T(v_1^b, …, v_r^b, t^b). There are r² operators in total, all raising the degree of the same variable x. Before each one, the x-degree is at most r² − 1 < m + 1, which is at most the source degree. Injectivity then gives f = 0, so T vanishes on pure powers and hence T = 0. This accumulation is where the quadratic bound a(a − 1) comes from.

Edit after the leak audit (December 2, 2026): statement.md adds "(the cases $a \le 1$ are trivial)" after "all integers $a \ge 2$" in P, and the explanatory sentence now says "for all $a \ge 1$" instead of "for all $a \ge 2$"; formal.lean is unchanged and keeps `2 ≤ a`.
