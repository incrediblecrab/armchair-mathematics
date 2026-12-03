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


#check Submodule.span_mul_span
#check Submodule.span_pow
#check Submodule.mul_mem_mul
#check Submodule.smul_mem
#check Set.image_univ
#check Set.range_comp
#check Set.mem_pow
#check Finset.prod_mem_prod
#check Fintype.sum_equiv
#check Equiv.sum_comp
#check Equiv.Perm.sum_comp
#check Finset.sum_bij'
#check Fintype.sum_prod_type
#check Finset.sum_comm
#check Finset.sum_erase_add
#check Finset.sum_erase_eq_sub
#check Finset.sum_sdiff
#check Equiv.swap_apply_of_ne_of_ne
#check Equiv.swap_apply_left
#check Equiv.mul_apply
#check Equiv.Perm.mul_apply
#check List.prod_append
#check List.flatMap_cons
#check Multiset.prod_map_mul
#check Multiset.prod_add
#check Finset.prod_update_of_mem
#check Finset.prod_erase_mul
#check Finset.prod_fiberwise
#check Finset.card_congr
#check Equiv.Perm.extendDomain
#check Equiv.Perm.ofSubtype
#check Equiv.Perm.decomposeFin
#check Fintype.card_perm
#check Finset.prod_bij



end Problem
