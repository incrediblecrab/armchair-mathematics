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
#check Matrix.det_vandermonde_ne_zero_iff
#check Matrix.det_vandermonde
#check Matrix.mulVec_surjective_iff_isUnit
#check Matrix.vecMul_surjective_iff_isUnit
#check Matrix.exists_mulVec_eq
#check Matrix.vecMul
#check Matrix.vecMul_mul
#check Matrix.mul_nonsing_inv
#check Matrix.nonsing_inv_mul
#check Finset.exists_subset_card_eq
#check Finset.card_compl
#check Finset.card_biUnion_le
#check Finset.equivFin
#check Fintype.equivFinOfCardEq
#check Fin.prod_univ_succAbove
#check Fin.succAbove
#check Finset.prod_erase_mul
#check Equiv.prod_comp
#check Submodule.sum_mem
#check MvPolynomial.C_mul'
#check MvPolynomial.smul_eq_C_mul
#check Finset.sum_mul
#check Finset.sum_comm
#check Finset.prod_update_of_mem
#check Finset.card_lt_card
#check Finset.card_le_card_of_injOn
#check Finset.card_image_of_injective
#check Finset.card_le_one
#check Set.range_comp



end Problem
