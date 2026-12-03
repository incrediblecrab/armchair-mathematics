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


#check MultilinearMap.mkPiAlgebra
#check MultilinearMap.compLinearMap
#check MultilinearMap.codRestrict
#check MultilinearMap.map_update_add
#check MultilinearMap.map_update_smul
#check MultilinearMap.map_update_zero
#check Submodule.span_induction
#check Submodule.map_span
#check Submodule.map_subtype_top
#check Submodule.map_injective_of_injective
#check Submodule.mem_map
#check Finset.prod_univ_sum
#check Fintype.prod_sum
#check Finset.sum_fiberwise
#check Finset.sum_fiberwise_of_maps_to
#check Finset.sum_subset
#check Finset.sum_sdiff
#check Finset.strongInductionOn
#check Finset.ssubset_iff_subset_ne
#check Finset.image_subset_iff
#check Finset.sum_subtype
#check Equiv.ofBijective
#check Finite.surjective_iff_bijective
#check Fintype.bijective_iff_surjective_and_card
#check Fintype.card_perm
#check Equiv.prod_comp
#check Fintype.sum_equiv
#check Finset.sum_bij'
#check Submodule.smul_mem_iff
#check Finset.sum_pow
#check MultilinearMap.ext_of_diag



end Problem
