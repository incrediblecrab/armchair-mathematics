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


#check Finsupp.linearCombination
#check Finsupp.linearCombination_single
#check MvPolynomial.monomial_mul
#check MvPolynomial.monomial_add
#check MvPolynomial.monomial_zero
#check MvPolynomial.X
#check Finset.prod_sum
#check Fintype.prod_sum
#check Fintype.sum_prod_type
#check Equiv.sum_comp
#check Equiv.prod_comp
#check Equiv.piCongrLeft
#check Equiv.piCongrLeft'
#check Equiv.sumPiEquivProdPi
#check Equiv.piEquivPiSubtypeProd
#check Fintype.prod_equiv
#check Finset.prod_fiberwise
#check Finset.prod_fiberwise_of_maps_to
#check Finset.prod_pow_eq_pow_sum
#check Finset.prod_pow_eq_prod_pow_div
#check Finset.sum_apply
#check Finsupp.finsetSum_apply
#check Finsupp.single_apply
#check Fintype.truncEquivFin
#check Fintype.equivOfCardEq
#check Fintype.card_perm
#check Finset.exists_subset_card_eq
#check Finset.prod_subtype
#check Finset.prod_bij
#check Finset.prod_ite_eq'
#check Fintype.prod_eq_prod_subtype_mul_prod_subtype
#check Multiset.prod_map_count
#check Finset.prod_pow_count
#check MvPolynomial.X_pow_eq_monomial
#check Finsupp.lsum
#check AddMonoidAlgebra.single



end Problem
