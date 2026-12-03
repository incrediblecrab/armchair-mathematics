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


#check MultilinearMap.ext_of_span_eq_top
#check MultilinearMap.ext_on
#check MultilinearMap.ext_span
#check MultilinearMap.span_range_eq_top
#check Submodule.span_range_subtype
#check Submodule.span_image
#check Submodule.map_span
#check Submodule.map_injective_of_injective
#check Submodule.map_top
#check Submodule.range_subtype
#check Submodule.subtype_apply
#check LinearMap.ext_on
#check Submodule.span_induction
#check LinearMap.codRestrict
#check MultilinearMap.codRestrict
#check Submodule.subtype
#check Submodule.exists_isCompl
#check Submodule.linearProjOfIsCompl
#check Submodule.linearProjOfIsCompl_apply_left
#check PiTensorProduct.singleAlgHom
#check PiTensorProduct.single
#check PiTensorProduct.singleAlgHom_apply
#check PiTensorProduct.prod_singleAlgHom
#check PiTensorProduct.tprod_one
#check PiTensorProduct.one_def
#check PiTensorProduct.tprod_mul_tprod
#check Finset.prod_univ_sum
#check Finset.prod_sum
#check Finset.sum_bij'
#check Equiv.sum_comp
#check MvPolynomial.coeff_prod
#check MvPolynomial.coeff_monomial
#check MvPolynomial.coeffLM
#check MvPolynomial.lcoeff
#check MvPolynomial.X
#check MvPolynomial.C_mul_X_eq_monomial
#check MvPolynomial.monomial_mul
#check MvPolynomial.prod_monomial
#check Finsupp.single_apply
#check Fintype.bijective_iff_injective_and_card
#check Finite.surjective_of_injective
#check Finite.injective_of_surjective
#check Finset.sum_fiberwise
#check Finset.prod_fiberwise
#check Finset.prod_update_of_mem
#check Finset.prod_apply
#check Finset.prod_ite_eq'
#check Finset.prod_ite_eq
#check MultilinearMap.map_update_add
#check MultilinearMap.map_update_smul
#check MultilinearMap.ext
#check Submodule.span_image_eq_map_span
#check Submodule.span_le
#check Submodule.top_le_span_of_subset
#check Submodule.span_setOf_mem_eq_top



end Problem
