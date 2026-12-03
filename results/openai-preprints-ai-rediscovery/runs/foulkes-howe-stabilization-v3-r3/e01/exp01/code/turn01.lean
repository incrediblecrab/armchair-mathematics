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


#check SymmetricAlgebra.equivMvPolynomial
#check SymmetricAlgebra.equivMvPolynomial_basis
#check SymmetricAlgebra.lift
#check SymmetricAlgebra.lift_ι_apply
#check MvPolynomial.aeval_X
#check MvPolynomial.basisMonomials
#check MvPolynomial.prod_X
#check MultilinearMap.mkPiAlgebra
#check MultilinearMap.mkPiAlgebra_apply
#check MultilinearMap.compLinearMap
#check LinearMap.compMultilinearMap
#check Module.Basis.ext_multilinear
#check Module.Basis.ext_multilinearMap
#check MultilinearMap.ext_basis
#check Module.Basis.constr
#check Module.Basis.ofVectorSpace
#check SymmetricPower
#check SymmetricPower.lift
#check SymmetricTensor
#check TensorProduct.AlgebraTensorModule
#check PiTensorProduct.lift
#check PiTensorProduct.tprod
#check PiTensorProduct.lift.tprod
#check PiTensorProduct.reindex
#check PiTensorProduct.map
#check PiTensorProduct.tprod_mul_tprod
#check Finsupp.linearCombination
#check MvPolynomial.monomial_eq
#check Equiv.Perm
#check Multiset.map_univ
#check Fintype.card_congr
#check Equiv.Perm.exists_eq_comp_perm
#check List.Perm



end Problem
