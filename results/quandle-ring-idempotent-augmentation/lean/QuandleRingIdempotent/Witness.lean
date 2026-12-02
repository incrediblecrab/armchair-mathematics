import QuandleRingIdempotent.Statement
import QuandleRingIdempotent.Data

/-!
# The counterexample

`u = ∑ c_i e_{g_{s i}}` in ℤ[Conj(A₅)] satisfies u·u = u, u ≠ 0 and ε(u) = 0, so both forms
of Conjecture 6.2 are false.
-/

set_option linter.unusedSectionVars false

open Finsupp
open scoped Quandles

namespace ENS62

/-! ## Generic lemmas -/

theorem mulOp_sum_single {X ι : Type} (op : X → X → X) (s : Finset ι) (f : ι → X) (a b : ι → ℤ) :
    mulOp op (∑ i ∈ s, single (f i) (a i)) (∑ j ∈ s, single (f j) (b j)) =
      ∑ i ∈ s, ∑ j ∈ s, single (op (f i) (f j)) (a i * b j) := by
  classical
  have foldSingles (c : ι → ℤ) (h : X → ℤ → (X →₀ ℤ))
      (h0 : ∀ x, h x 0 = 0)
      (hadd : ∀ x p q, h x (p + q) = h x p + h x q) :
      (∑ i ∈ s, single (f i) (c i)).sum h = ∑ i ∈ s, h (f i) (c i) := by
    rw [← Finsupp.sum_finsetSum_index h0 hadd]
    exact Finset.sum_congr rfl fun i _ => Finsupp.sum_single_index (h0 (f i))
  have rightSum (x : X) (m : ℤ) :
      (∑ j ∈ s, single (f j) (b j)).sum (fun y n => single (op x y) (m * n)) =
        ∑ j ∈ s, single (op x (f j)) (m * b j) := by
    apply foldSingles b
    · intro y
      simp
    · intro y p q
      simp [mul_add, Finsupp.single_add]
  unfold mulOp
  simp only [rightSum]
  apply foldSingles a
  · intro x
    simp
  · intro x p q
    simp [add_mul, Finsupp.single_add, Finset.sum_add_distrib]

theorem aug_sum_single {X ι : Type} (s : Finset ι) (f : ι → X) (a : ι → ℤ) :
    aug (∑ i ∈ s, single (f i) (a i)) = ∑ i ∈ s, a i := by
  classical
  unfold aug
  rw [← Finsupp.sum_finsetSum_index (h := fun (_ : X) (n : ℤ) => n)
    (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Finset.sum_congr rfl fun i _ => Finsupp.sum_single_index rfl

-- evaluation of a finite sum of singles on a type with decidable equality
theorem sum_single_apply {Y ι : Type} [DecidableEq Y] (s : Finset ι) (f : ι → Y) (a : ι → ℤ) (y : Y) :
    (∑ i ∈ s, single (f i) (a i)) y = ∑ i ∈ s, if f i = y then a i else 0 := by
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]

open Data

/-! ## The witness in any group containing the 60 permutations -/

section Witness

variable {G : Type} [Group G] (φ : Fin 60 → G)

/-- u = ∑ c_i e_{g_{s i}} in ℤ[Conj G]. -/
noncomputable def u : Quandle.Conj G →₀ ℤ := ∑ i : Fin 27, single (φ (s i)) (c i)

noncomputable def v60 : Fin 60 →₀ ℤ := ∑ i : Fin 27, single (s i) (c i)

theorem u_eq : u φ = mapDomain φ v60 := by
  simp [u, v60, mapDomain_finsetSum, mapDomain_single]

theorem star_conj (x y : Quandle.Conj G) : star x y = y * x * y⁻¹ := by
  simp [star]

theorem v60_mul : (∑ i : Fin 27, ∑ j : Fin 27, single (T i j) (c i * c j) : Fin 60 →₀ ℤ) = v60 := by
  ext k
  simp only [v60, finsetSum_apply, single_apply]
  exact conv_check k

variable {φ}

theorem u_mul (hT : ∀ i j : Fin 27, φ (s j) * φ (s i) = φ (T i j) * φ (s j)) :
    qmul (u φ) (u φ) = u φ := by
  have h1 : qmul (u φ) (u φ) = ∑ i : Fin 27, ∑ j : Fin 27, single (φ (T i j)) (c i * c j) := by
    unfold qmul u
    rw [mulOp_sum_single]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [star_conj, hT i j, mul_inv_cancel_right]
  rw [h1, u_eq, ← v60_mul, mapDomain_finsetSum]
  simp only [mapDomain_finsetSum, mapDomain_single]

theorem u_ne (hinj : Function.Injective φ) : u φ ≠ 0 := by
  rw [u_eq]
  intro h
  have h0 : v60 = 0 := mapDomain_injective hinj (h.trans mapDomain_zero.symm)
  have h2 : v60 (s 0) = 0 := by rw [h0]; rfl
  apply nonzero_check
  have h3 : v60 (s 0) = ∑ i : Fin 27, if s i = s 0 then c i else 0 := by
    simp only [v60, finsetSum_apply, single_apply]
  rw [← h3, h2]

theorem aug_u : aug (u φ) = 0 := by
  rw [u, aug_sum_single]
  exact aug_check

theorem not_conjecture62_of (hinj : Function.Injective φ)
    (hT : ∀ i j : Fin 27, φ (s j) * φ (s i) = φ (T i j) * φ (s j)) : ¬ Conjecture62 := by
  intro h
  have := h (Quandle.Conj G) (u φ) (u_ne hinj) (u_mul hT)
  rw [aug_u] at this
  exact absurd this (by decide)

theorem paper_quandle_conj : IsPaperQuandle fun x y : G => y * x * y⁻¹ where
  nonempty := ⟨1⟩
  bijective y := ⟨fun a b h => by simpa using h, fun x => ⟨y⁻¹ * x * y, by beta_reduce; group⟩⟩
  hom x w y := by group
  fixes y := by group

theorem not_conjecture62Paper_of (hinj : Function.Injective φ)
    (hT : ∀ i j : Fin 27, φ (s j) * φ (s i) = φ (T i j) * φ (s j)) : ¬ Conjecture62Paper := by
  intro h
  have hop : (fun x y : G => y * x * y⁻¹) = (star : Quandle.Conj G → Quandle.Conj G → Quandle.Conj G) := by
    funext x y; exact (star_conj x y).symm
  have hm : mulOp (fun x y : G => y * x * y⁻¹) (u φ) (u φ) = u φ := by
    rw [hop]; exact u_mul hT
  have := h G _ paper_quandle_conj (u φ) (u_ne hinj) hm
  rw [aug_u] at this
  exact absurd this (by decide)

end Witness

/-! ## A₅ = `alternatingGroup (Fin 5)` -/

/-- The permutation with index `i`, as an element of Mathlib's A₅. -/
def a5 (i : Fin 60) : alternatingGroup (Fin 5) :=
  ⟨perm i, Equiv.Perm.mem_alternatingGroup.2 (perm_sign i)⟩

theorem a5_injective : Function.Injective a5 := fun _ _ h =>
  perm_injective (congrArg Subtype.val h)

theorem a5_table (i j : Fin 27) : a5 (s j) * a5 (s i) = a5 (T i j) * a5 (s j) :=
  Subtype.ext (perm_table i j)

/-- The 60 indices are all of A₅. -/
theorem a5_bijective : Function.Bijective a5 := by
  refine (Fintype.bijective_iff_injective_and_card a5).2 ⟨a5_injective, ?_⟩
  rw [Fintype.card_fin, card_alternatingGroup, Fintype.card_fin]
  decide

/-- The counterexample lives in ℤ[Conj(A₅)], Mathlib's conjugation quandle of
`alternatingGroup (Fin 5)`. -/
theorem idempotent_A5 :
    qmul (u a5) (u a5) = u a5 ∧ u a5 ≠ 0 ∧ aug (u a5) = 0 :=
  ⟨u_mul a5_table, u_ne a5_injective, aug_u⟩

theorem not_conjecture62 : ¬ Conjecture62 :=
  not_conjecture62_of a5_injective a5_table

theorem not_conjecture62Paper : ¬ Conjecture62Paper :=
  not_conjecture62Paper_of a5_injective a5_table

/-- The same element in ℤ[Conj(S₅)]: does not use `Equiv.Perm.sign`. -/
theorem not_conjecture62_S5 : ¬ Conjecture62 :=
  not_conjecture62_of perm_injective perm_table

end ENS62
