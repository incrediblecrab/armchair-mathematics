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


noncomputable def distinctCol {L R : Type*} (s : Finset L) (c : L → R) : ℂ := by
  classical
  exact if Set.InjOn c (↑s : Set L) then 1 else 0

noncomputable def anchoredCol {L R : Type*} (i : L) (s : Finset L) (c : L → R) : ℂ := by
  classical
  exact if ∀ j ∈ s, c j = c i then 1 else 0

inductive ColumnExpr {L : Type*} (R : Type*) [DecidableEq L] :
    Finset L → ((L → R) → ℂ) → Prop
  | one : ColumnExpr R ∅ 1
  | col (s : Finset L) : ColumnExpr R s (distinctCol s)
  | zero (s : Finset L) : ColumnExpr R s 0
  | add {s f g} : ColumnExpr R s f → ColumnExpr R s g → ColumnExpr R s (f + g)
  | smul {s f} (z : ℂ) : ColumnExpr R s f → ColumnExpr R s (z • f)
  | mul {s t f g} : Disjoint s t → ColumnExpr R s f → ColumnExpr R t g →
      ColumnExpr R (s ∪ t) (f * g)

theorem ColumnExpr.sum_finset {L R I : Type*} [DecidableEq L] (s : Finset L)
    (t : Finset I) (f : I → (L → R) → ℂ) (h : ∀ i ∈ t, ColumnExpr R s (f i)) :
    ColumnExpr R s (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (ColumnExpr.zero (R := R) s)
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact .add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

#check Finset.sum_powerset_apply_card
#check Finset.powersetCard
#check Finset.card_powersetCard
#check Finset.sum_filter
#check Finset.sum_subset
#check Finset.card_sdiff_of_subset
#check Set.InjOn.union
#check Finset.card_le_one
#check Finset.card_eq_one
#check Nat.choose_succ_self_right
#check Nat.choose_succ_self
#check Finset.sum_eq_single
#check Finset.union_sdiff_of_subset
#check Finset.insert_union



end Problem
