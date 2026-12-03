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


#check PiTensorProduct.tprod_mul_tprod
#check PiTensorProduct.algebraMap
#check PiTensorProduct.singleAlgHom
#check PiTensorProduct.includeRight
#check PiTensorProduct.single
#check PiTensorProduct.one_def
#check PiTensorProduct.lift.tprod
#check PiTensorProduct.lift_tprod
#check PiTensorProduct.map
#check PiTensorProduct.ext
#check PiTensorProduct.tprod_mul
#check LinearMap.exists_leftInverse_of_injective
#check Submodule.exists_isCompl
#check Submodule.linearProjOfIsCompl
#check Submodule.linearProjOfIsCompl_apply_left
#check MultilinearMap.ext_of_span_eq_top
#check MultilinearMap.ext_on
#check MultilinearMap.map_mem_span
#check Submodule.map_span
#check Submodule.span_range_subtype
#check Submodule.map_subtype_top
#check Submodule.map_injective_of_injective
#check MultilinearMap.codRestrict
#check MultilinearMap.mkPiAlgebra_apply
#check MvPolynomial.coeffLM
#check MvPolynomial.coeff_monomial
#check MvPolynomial.monomial_prod
#check MvPolynomial.prod_monomial
#check Finsupp.finsetSum_apply
#check Finset.card_filter
#check Fintype.bijective_iff_injective_and_card
#check Finite.surjective_iff_bijective
#check Equiv.ofBijective
#check Finset.sum_bij'
#check Equiv.ofInjective
#check Function.update
#check Function.updateFinset
#check Finset.prod_update_of_mem
#check Finset.prod_ite_eq'
#check Finset.prod_ite_eq
#check LinearMap.lsingle
#check Algebra.TensorProduct.includeLeft
#check TensorProduct.map
#check TensorProduct.lift
#check SymmetricPower.lift
#check SymmetricPower.tprod
#check SymmetricAlgebra.isInternal
#check SymmetricAlgebra.GradedAlgebra
#check SymmetricAlgebra.equivMvPolynomial
#check MvPolynomial.coeff_prod



end Problem
