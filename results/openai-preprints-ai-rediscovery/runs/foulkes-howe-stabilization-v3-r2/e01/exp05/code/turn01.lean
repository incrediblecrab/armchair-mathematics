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


#check Matrix.vandermonde
#check Matrix.det_vandermonde
#check Matrix.vandermonde_mulVec
#check Matrix.inv_mul_of_invertible
#check Matrix.nonsing_inv_mul
#check Matrix.mulVec_mulVec
#check Matrix.mulVec
#check Matrix.mul_apply
#check Matrix.isUnit_iff_isUnit_det
#check Matrix.vandermonde_apply
#check LinearMap.lsum
#check Finset.exists_subset_card_eq
#check Finset.equivFin
#check Fintype.equivFinOfCardEq
#check Submodule.sum_mem
#check Finset.prod_update_of_mem
#check Finset.prod_erase_mul
#check Function.update_self
#check Function.update_of_ne
#check Equiv.prod_comp
#check Equiv.swap_apply_self
#check Finset.card_biUnion_le
#check Finset.card_compl
#check Finset.ssubset_iff_subset_ne
#check Finset.card_lt_card
#check Finset.exists_max_image
#check Finset.card_image_iff
#check Finset.card_image_le
#check Finset.card_image_of_injOn
#check Finset.one_lt_card
#check Finset.exists_ne_map_eq_of_card_lt_of_maps_to
#check Finset.image_erase_subset
#check Finset.induction_on
#check Submodule.span_induction



end Problem
