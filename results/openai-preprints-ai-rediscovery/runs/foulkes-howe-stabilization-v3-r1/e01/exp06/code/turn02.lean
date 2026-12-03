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


theorem symPow_induction {n : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    (Q : SymPow n V → Prop) (hgen : ∀ v, Q (symMonomial n V v))
    (hzero : Q 0) (hadd : ∀ x y, Q x → Q y → Q (x + y))
    (hsmul : ∀ (c : ℂ) x, Q x → Q (c • x)) : ∀ x, Q x := by
  rintro ⟨x, hx⟩
  change x ∈ Submodule.span ℂ (Set.range (symMonomialRaw n V)) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    exact hgen v
  | zero => exact hzero
  | add x y hx hy ihx ihy => exact hadd ⟨x, hx⟩ ⟨y, hy⟩ ihx ihy
  | smul c x hx ih => exact hsmul c ⟨x, hx⟩ ih

theorem symPow_tuple_induction {m n : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    (Q : (Fin m → SymPow n V) → Prop)
    (hgen : ∀ v : Fin m → Fin n → V, Q (fun i => symMonomial n V (v i)))
    (hzero : ∀ x i, Q (Function.update x i 0))
    (hadd : ∀ x i y z, Q (Function.update x i y) → Q (Function.update x i z) →
      Q (Function.update x i (y + z)))
    (hsmul : ∀ x i (c : ℂ) y, Q (Function.update x i y) →
      Q (Function.update x i (c • y))) : ∀ x, Q x := by
  classical
  suffices H : ∀ (s : Finset (Fin m)) (x : Fin m → SymPow n V),
      (∀ i, i ∉ s → ∃ v, x i = symMonomial n V v) → Q x by
    exact fun x => H Finset.univ x (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    choose v hv using fun i => hx i (by simp)
    rw [show x = (fun i => symMonomial n V (v i)) from funext hv]
    exact hgen v
  | @insert i s hi ih =>
    intro x hx
    suffices H : ∀ t, Q (Function.update x i t) by simpa using H (x i)
    apply symPow_induction _ _ (hzero x i) (hadd x i) (hsmul x i)
    intro v
    apply ih
    intro j hj
    by_cases h : j = i
    · subst j
      exact ⟨v, by simp⟩
    · simpa [Function.update_of_ne h] using hx j (by simp [h, hj])

#check MultilinearMap.mkPiAlgebra
#check MultilinearMap.compLinearMap
#check MultilinearMap.codRestrict
#check MultilinearMap.map_update_add
#check MultilinearMap.map_update_smul
#check MultilinearMap.map_update_zero
#check MultilinearMap.map_sum
#check SymmetricAlgebra.lift
#check SymmetricAlgebra.lift_ι_apply
#check Finset.sum_pow
#check Finset.sum_powerset_apply_card
#check MultilinearMap.ext_polarization



end Problem
