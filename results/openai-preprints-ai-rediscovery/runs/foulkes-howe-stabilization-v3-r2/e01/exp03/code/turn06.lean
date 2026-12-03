import Mathlib

universe u

namespace Problem

noncomputable def symMonomialRaw (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (v : Fin n → V) : SymmetricAlgebra ℂ V :=
  ∏ i : Fin n, SymmetricAlgebra.ι ℂ V (v i)

noncomputable def symPowSubmodule (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    Submodule ℂ (SymmetricAlgebra ℂ V) :=
  Submodule.span ℂ (Set.range (symMonomialRaw n V))

abbrev SymPow (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :=
  ↥(symPowSubmodule n V)

noncomputable def symMonomial (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (v : Fin n → V) : SymPow n V :=
  ⟨symMonomialRaw n V v, Submodule.subset_span (Set.mem_range_self v)⟩

noncomputable def canonicalFormula (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (v : Fin b → Fin a → V) : SymPow a (SymPow b V) := by
  classical
  exact
    ((a.factorial : ℂ) ^ b)⁻¹ •
      ∑ σ : Fin b → Equiv.Perm (Fin a),
        symMonomial a (SymPow b V)
          (fun i => symMonomial b V (fun j => v j ((σ j) i)))

def IsCanonicalMap (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V)) : Prop :=
  ∀ v : Fin b → Fin a → V,
    μ (symMonomial b (SymPow a V) (fun j => symMonomial a V (v j))) =
      canonicalFormula a b V v

def P : Prop :=
  ∃ k : ℕ, ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (a b : ℕ),
    2 ≤ a → a ^ k + k ≤ b →
      ∃ μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V),
        IsCanonicalMap a b V μ ∧ Function.Surjective μ ∧
          ∀ ν : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V),
            IsCanonicalMap a b V ν → ν = μ


noncomputable def packedTable {L : Type*} [Fintype L] {a b : ℕ}
    {V : Type u} [AddCommGroup V] (p : L → Fin b) (y : L → V)
    (t : Fin b → V) (c : L → Fin a) (j : Fin b) (i : Fin a) : V := by
  classical
  exact t j + ∑ l, if p l = j ∧ c l = i then y l - t j else 0

noncomputable def packedWeight {L : Type*} {a b : ℕ} (p : L → Fin b)
    (c : L → Fin a) : ℂ := by
  classical
  exact if Function.Injective (fun l => (p l, c l)) then 1 else 0

theorem packedTable_sum_mem_range {L : Type*} [Fintype L] (a b : ℕ)
    (V : Type u) [AddCommGroup V] [Module ℂ V]
    (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V))
    (hμ : IsCanonicalMap a b V μ) (p : L → Fin b) (y : L → V) (t : Fin b → V) :
    (∑ c : L → Fin a, packedWeight p c • symMonomial a (SymPow b V)
      (fun i => symMonomial b V (fun j => packedTable p y t c j i))) ∈ LinearMap.range μ := by
  classical
  let T := packedTable p y t
  let out (c : L → Fin a) := symMonomial a (SymPow b V)
    (fun i => symMonomial b V (fun j => T c j i))
  let inp (c : L → Fin a) := symMonomial b (SymPow a V)
    (fun j => symMonomial a V (T c j))
  let e (σ : Fin b → Equiv.Perm (Fin a)) : Equiv.Perm (L → Fin a) :=
    Equiv.piCongrRight fun l : L => (σ (p l)).symm
  have he (σ) (c : L → Fin a) (l : L) : e σ c l = (σ (p l)).symm (c l) := rfl
  have ht (σ) (c : L → Fin a) (j : Fin b) (i : Fin a) :
      T c j (σ j i) = T (e σ c) j i := by
    unfold T packedTable
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    have hh : (p l = j ∧ c l = σ j i) ↔ (p l = j ∧ e σ c l = i) := by
      by_cases hp : p l = j
      · simp only [hp, true_and, he]
        constructor
        · intro h
          rw [h, Equiv.symm_apply_apply]
        · intro h
          simpa using congrArg (σ j) h
      · simp [hp]
    simp only [hh]
  have hw (σ) (c : L → Fin a) : packedWeight p (e σ c) = packedWeight p c := by
    have hh : Function.Injective (fun l => (p l, e σ c l)) ↔
        Function.Injective (fun l => (p l, c l)) := by
      constructor
      · intro h l m hlm
        obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp hlm
        exact h (Prod.ext h₁ (by simp only [he, h₁, h₂]))
      · intro h l m hlm
        obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp hlm
        apply h
        apply Prod.ext h₁
        have h₃ : (σ (p m)).symm (c l) = (σ (p m)).symm (c m) := by
          simpa only [he, h₁] using h₂
        exact (σ (p m)).symm.injective h₃
    simp only [packedWeight, hh]
  let d : ℂ := (a.factorial : ℂ) ^ b
  have hmap (c : L → Fin a) : μ (inp c) =
      d⁻¹ • ∑ σ : Fin b → Equiv.Perm (Fin a), out (e σ c) := by
    rw [show μ (inp c) = canonicalFormula a b V (T c) from hμ (T c)]
    unfold canonicalFormula
    simp only [out, ht, d]
  have hsum (σ) : (∑ c, packedWeight p c • out (e σ c)) =
      ∑ c, packedWeight p c • out c := by
    calc
      _ = ∑ c, packedWeight p (e σ c) • out (e σ c) := by simp only [hw]
      _ = _ := Equiv.sum_comp (e σ) (fun c => packedWeight p c • out c)
  have hc : (Fintype.card (Fin b → Equiv.Perm (Fin a)) : ℂ) = d := by
    simp [Fintype.card_fun, Fintype.card_perm, d]
  have hd : d ≠ 0 := by dsimp [d]; positivity
  refine ⟨∑ c, packedWeight p c • inp c, ?_⟩
  change μ (∑ c, packedWeight p c • inp c) = ∑ c, packedWeight p c • out c
  simp only [map_sum, map_smul, hmap]
  calc
    _ = d⁻¹ • ∑ c, ∑ σ, packedWeight p c • out (e σ c) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro c _
      rw [smul_comm (packedWeight p c) d⁻¹, Finset.smul_sum (packedWeight p c)]
    _ = d⁻¹ • ∑ σ, ∑ c, packedWeight p c • out (e σ c) := by rw [Finset.sum_comm]
    _ = _ := by
      simp only [hsum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
        hc, smul_smul, inv_mul_cancel₀ hd, one_smul]

theorem packedTable_row_product {L : Type*} [Fintype L] {a b : ℕ}
    (V : Type u) [AddCommGroup V] [Module ℂ V]
    (p : L → Fin b) (y : L → V) (t : Fin b → V) (c : L → Fin a)
    (D : Finset (Fin b)) (x : V) (hp : ∀ l, p l ∈ D) (ht : ∀ j ∈ D, t j = x)
    (hv : Function.Injective fun l => (p l, c l)) (i : Fin a) :
    symMonomialRaw b V (fun j => packedTable p y t c j i) =
      (∏ j ∈ Finset.univ \ D, SymmetricAlgebra.ι ℂ V (t j)) *
      ((SymmetricAlgebra.ι ℂ V x) ^ (D.card - (Finset.univ.filter (fun l => c l = i)).card) *
       ∏ l ∈ Finset.univ.filter (fun l => c l = i), SymmetricAlgebra.ι ℂ V (y l)) := by
  classical
  let s := Finset.univ.filter fun l => c l = i
  let K := s.image p
  let M (j) := SymmetricAlgebra.ι ℂ V (packedTable p y t c j i)
  have hrow {l} (hl : l ∈ s) : c l = i := (Finset.mem_filter.mp hl).2
  have hi : Set.InjOn p (↑s : Set L) := by
    intro l hl m hm h
    exact hv (Prod.ext h ((hrow hl).trans (hrow hm).symm))
  have hKD : K ⊆ D := by
    intro j hj
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hj
    exact hp l
  have hKcard : K.card = s.card := Finset.card_image_of_injOn hi
  have hempty (j) (hj : j ∉ K) : packedTable p y t c j i = t j := by
    unfold packedTable
    rw [Finset.sum_eq_zero, add_zero]
    intro l _
    apply if_neg
    rintro ⟨hl,hc⟩
    exact hj (Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, hl⟩)
  have hocc (l) (hl : l ∈ s) : packedTable p y t c (p l) i = y l := by
    unfold packedTable
    rw [Finset.sum_eq_single l]
    · simp [hrow hl]
    · intro m _ hml
      apply if_neg
      rintro ⟨h₁,h₂⟩
      exact hml (hv (Prod.ext h₁ (h₂.trans (hrow hl).symm)))
    · simp
  have split (A B : Finset (Fin b)) (h : A ⊆ B) :
      (∏ j ∈ B, M j) = (∏ j ∈ B \ A, M j) * ∏ j ∈ A, M j :=
    (Finset.prod_sdiff h).symm
  have hout : (∏ j ∈ Finset.univ \ D, M j) =
      ∏ j ∈ Finset.univ \ D, SymmetricAlgebra.ι ℂ V (t j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp only [M, hempty j (fun h => (Finset.mem_sdiff.mp hj).2 (hKD h))]
  have hh : (∏ j ∈ D \ K, M j) = SymmetricAlgebra.ι ℂ V x ^ (D.card - s.card) := by
    calc
      _ = ∏ _j ∈ D \ K, SymmetricAlgebra.ι ℂ V x := by
        apply Finset.prod_congr rfl
        intro j hj
        obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hj
        simp only [M, hempty j h₂, ht j h₁]
      _ = _ := by simp [Finset.card_sdiff_of_subset hKD, hKcard]
  have hk : (∏ j ∈ K, M j) = ∏ l ∈ s, SymmetricAlgebra.ι ℂ V (y l) := by
    unfold K
    rw [Finset.prod_image hi]
    apply Finset.prod_congr rfl
    intro l hl
    simp only [M, hocc l hl]
  change (∏ j ∈ Finset.univ, M j) = _
  rw [split D Finset.univ (Finset.subset_univ _), split K D hKD, hout, hh, hk]



end Problem
