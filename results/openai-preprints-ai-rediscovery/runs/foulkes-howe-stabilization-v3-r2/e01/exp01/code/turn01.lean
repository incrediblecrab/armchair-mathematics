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
#check SymmetricAlgebra.equivMvPolynomial_apply
#check SymmetricAlgebra.equivMvPolynomial_ι
#check SymmetricAlgebra.lift
#check SymmetricAlgebra.lift_ι_apply
#check SymmetricAlgebra.algHom_ext
#check MvPolynomial.funext
#check MvPolynomial.aeval_injective
#check MvPolynomial.aeval_eq_eval
#check MvPolynomial.aeval_X
#check MvPolynomial.coeff_prod
#check MvPolynomial.coeff_monomial
#check MvPolynomial.prod_X
#check MvPolynomial.monomial_sum_one
#check Fintype.prod_sum
#check Finset.prod_sum
#check Equiv.Perm
#check Fintype.bijective_iff_surjective_and_card
#check Finite.surjective_iff_bijective
#check Submodule.dualAnnihilator
#check Submodule.dualCoannihilator
#check Submodule.dualAnnihilator_dualCoannihilator_eq
#check Submodule.dualCoannihilator_dualAnnihilator_eq
#check Submodule.coe_dualCoannihilator
#check Submodule.fg_mul
#check Submodule.FG.mul
#check Submodule.FG.pow
#check Submodule.fg_iff_finiteDimensional
#check Module.Finite.of_surjective
#check LinearMap.finiteDimensional_range
#check Submodule.finiteDimensional_of_le
#check LinearMap.lsum
#check MultilinearMap.ext_span
#check MultilinearMap.ext_of_span_eq_top
#check MultilinearMap.mkPiAlgebra
#check MultilinearMap.domDomCongr
#check MultilinearMap.compLinearMap
#check Module.Basis.constr
#check Module.Basis.ofVectorSpace
#check Module.Free.chooseBasis



end Problem
