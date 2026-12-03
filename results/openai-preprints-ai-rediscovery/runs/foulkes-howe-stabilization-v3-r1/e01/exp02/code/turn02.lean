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


open scoped Pointwise

private theorem column_power_span {A I : Type*} [CommSemiring A] [Algebra ℂ A]
    (c : I → A) (d : ℕ) :
    (Submodule.span ℂ (Set.range c)) ^ d =
      Submodule.span ℂ (Set.range (fun C : Fin d → I => ∏ h, c (C h))) := by
  classical
  rw [Submodule.span_pow]
  congr 1
  ext x
  rw [Set.mem_pow]
  constructor
  · rintro ⟨f, rfl⟩
    choose g hg using fun i => (f i).property
    refine ⟨g, ?_⟩
    simp_rw [hg]
    simp [List.prod_ofFn]
  · rintro ⟨g, rfl⟩
    exact ⟨fun i => ⟨c (g i), Set.mem_range_self (g i)⟩, by simp [List.prod_ofFn]⟩

#check MvPolynomial.esymm
#check MvPolynomial.psum
#check MvPolynomial.psum_eq
#check MvPolynomial.esymm_mul_psum
#check MvPolynomial.psum_toFun
#check Multiset.esymm
#check Multiset.esymm_succ
#check Finset.prod_pow_eq_pow_sum
#check Finset.sum_pow
#check Finset.sum_pow_eq_sum_piAntidiag
#check Finset.sum_biUnion
#check Finset.sum_powerset_apply_card
#check Finset.prod_add
#check Finset.prod_sum
#check Finset.sum_involution
#check Finset.sum_fiberwise
#check Equiv.Perm.ofBijective
#check Equiv.Perm.viaFintypeEmbedding
#check Equiv.Perm.subsetCongr
#check Equiv.Perm.exists_map_finset_eq
#check Equiv.Perm.exists_extends
#check Equiv.Perm.extendDomain_apply_image
#check Finset.equivOfCardEq
#check Equiv.ofInjective
#check Fintype.equivOfCardEq
#check Equiv.sum_comp
#check List.prod_ofFn
#check Finset.sum_mem
#check Submodule.prod_mem_pow
#check Finset.prod_mem_pow
#check Finset.prod_induction_nonempty
#check Finset.prod_induction



end Problem
