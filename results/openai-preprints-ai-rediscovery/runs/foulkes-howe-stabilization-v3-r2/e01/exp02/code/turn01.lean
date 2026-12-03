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


#check SymmetricAlgebra.lift
#check SymmetricAlgebra.lift_ι_apply
#check MvPolynomial.basisMonomials
#check MvPolynomial.monomial_eq
#check MvPolynomial.X
#check MvPolynomial.X_pow_eq_monomial
#check MvPolynomial.monomial_mul
#check MvPolynomial.prod_X_eq_monomial
#check Basis.constr
#check Basis.constr_basis
#check Module.Basis.constr
#check Module.Basis.constr_basis
#check Module.Free.chooseBasis
#check MultilinearMap.ext_basis
#check MultilinearMap.ext
#check MultilinearMap.map_sum
#check MultilinearMap.map_smul_univ
#check MultilinearMap.mkPiAlgebra
#check MultilinearMap.mkPiAlgebraFin
#check MultilinearMap.compLinearMap
#check MultilinearMap.domDomCongr
#check LinearMap.compMultilinearMap
#check MultilinearMap.piLinearMap
#check MultilinearMap.piFamily
#check MultilinearMap.span_induction
#check Submodule.span_induction
#check Finsupp.linearCombination
#check Finsupp.lsum
#check Fintype.card_perm
#check Equiv.Perm.prod_comp
#check Equiv.sum_comp
#check Equiv.Perm
#check Multiset.exists_equiv_of_eq_map
#check Fintype.exists_equiv_map_eq
#check Finset.prod_fiberwise
#check Fintype.prod_sum
#check PiTensorProduct.lift
#check PiTensorProduct.tprod
#check SymmetricPower
`` notes



end Problem
