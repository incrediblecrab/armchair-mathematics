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


private noncomputable def padSlot (n : ℕ) (E : Type*) [AddCommGroup E] [Module ℂ E]
    (v : Fin n → E) (i : Fin n) : E →ₗ[ℂ] SymPow n E := by
  classical
  let c := ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, SymmetricAlgebra.ι ℂ E (v j)
  have he (y : E) :
      (symMonomial n E (Function.update v i y)).val = SymmetricAlgebra.ι ℂ E y * c := by
    change (∏ j, SymmetricAlgebra.ι ℂ E (Function.update v i y j)) = _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  exact {
    toFun := fun y => symMonomial n E (Function.update v i y)
    map_add' := by intro x y; apply Subtype.ext; simp [he, add_mul]
    map_smul' := by intro r x; apply Subtype.ext; simp [he, smul_mul_assoc]
  }

private theorem pad_one_replacement {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (U : Submodule ℂ F) (L : E →ₗ[ℂ] F)
    (s : Set E) {v : E} (hv : v ∈ Submodule.span ℂ s) (hbad : L v ∉ U) :
    ∃ w ∈ s, L w ∉ U := by
  by_contra! h
  exact hbad ((Submodule.span_le.mpr (p := U.comap L) h) hv)

#check Matrix.vandermonde
#check Matrix.det_vandermonde
#check Matrix.linearIndependent_rows_of_det_ne_zero
#check Matrix.linearIndependent_rows_iff_isUnit
#check LinearIndependent.span_eq_top_of_card_eq_finrank
#check Submodule.span_induction
#check Submodule.map_subtype_span
#check Finset.exists_subset_card_eq
#check Finset.card_biUnion_le
#check Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
#check Finset.prod_bij
#check Finset.prod_erase_mul
#check Equiv.ofBijective
#check Fintype.equivOfCardEq
#check Finset.card_compl
#check Finset.card_sdiff_of_subset
#check Multiset.prod_map_erase



end Problem
