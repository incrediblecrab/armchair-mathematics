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


#check PiTensorProduct.tprod_one
#check PiTensorProduct.one_def
#check PiTensorProduct.singleAlgHom_apply
#check PiTensorProduct.single
#check PiTensorProduct.prod_single
#check PiTensorProduct.tprod_eq_prod_single
#check PiTensorProduct.lift.tprod
#check PiTensorProduct.lift_tprod
#check PiTensorProduct.tprod_smul
#check MultilinearMap.map_smul_univ
#check MultilinearMap.codRestrict
#check MultilinearMap.map_span
#check MultilinearMap.map_sum_finset
#check Submodule.span_range_subtype
#check Submodule.map_subtype_top
#check Submodule.map_span
#check Matrix.det_vandermonde
#check Matrix.vandermonde
#check Matrix.vandermonde_mulVec
#check Matrix.eq_zero_of_mulVec_eq_zero
#check Matrix.mulVec_injective_iff_isUnit
#check Module.Dual.exists_dual_vector
#check Submodule.dualAnnihilator_dualCoannihilator_eq
#check Submodule.dualAnnihilator
#check Polynomial.funext
#check Polynomial.coeff_X_pow
#check Polynomial.coeff_C_mul_X_pow
#check Polynomial.eval_finset_sum
#check Fin.sum_univ_eq_sum_range
#check Finset.prod_update_of_mem
#check Finset.prod_pi_mulSingle
#find (∏ i, (PiTensorProduct.singleAlgHom _ i) _) = (PiTensorProduct.tprod _) _
#find MultilinearMap _ _ _ → Submodule _ _
#find (∀ _ ∈ _, _ = 0) → _ ∈ Submodule.span _ _
#find (Finset.univ.pi _).card = _
#find _ ∈ Submodule.span _ (Set.range fun x => _ ^ _)



end Problem
