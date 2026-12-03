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


#check Fintype.prod_sum
#check Finset.prod_univ_sum
#check Finset.prod_sum
#check Finset.prod_ite
#check Finset.sum_fiberwise_of_maps_to
#check Finset.sum_fiberwise
#check Finset.strongInductionOn
#check Finset.sum_erase_add
#check Finset.prod_equiv
#check Equiv.ofBijective
#check Finite.surjective_iff_bijective
#check Finite.injective_iff_surjective
#check MultilinearMap.mkPiAlgebra
#check MultilinearMap.codRestrict
#check MultilinearMap.compLinearMap
#check MultilinearMap.ext
#check MultilinearMap.ext_span
#check MultilinearMap.map_update_add
#check MultilinearMap.map_update_smul
#check LinearMap.compMultilinearMap
#check Submodule.span_image
#check Submodule.span_induction
#check Submodule.map_subtype_span
#check Submodule.span_range_eq_top_iff
#check SymmetricAlgebra.lift
#check SymmetricAlgebra.lift_ι_apply
#check LinearMap.domRestrict
#check LinearMap.codRestrict
#check Pi.basisFun
#check Module.Basis.constr_basis
#check Finset.prod_ite_zero



end Problem
