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
noncomputable section

private abbrev ORing (a d : ℕ) := MvPolynomial (Fin a × Fin d) ℂ
private def oX {a d : ℕ} (i : Fin a) (j : Fin d) : ORing a d :=
  MvPolynomial.X (i,j)
private def oAtom {a d : ℕ} (i : Fin a) : Option (Fin d) → ORing a d
  | none => 1
  | some j => oX i j
private def oCol {a d : ℕ} (c : Fin a → Option (Fin d)) : ORing a d :=
  ∑ σ : Equiv.Perm (Fin a), ∏ i, oAtom (σ i) (c i)
private def oM (a d : ℕ) : Submodule ℂ (ORing a d) :=
  Submodule.span ℂ (Set.range oCol)

private theorem col_in {a d} (c : Fin a → Option (Fin d)) : oCol c ∈ oM a d :=
  Submodule.subset_span (Set.mem_range_self c)

private theorem unit_in (a d) : (1 : ORing a d) ∈ oM a d := by
  have h := col_in (d := d) (fun _ : Fin a => none)
  have he : oCol (fun _ : Fin a => (none : Option (Fin d))) =
      (a.factorial : ℂ) • (1 : ORing a d) := by
    simp [oCol, oAtom, Fintype.card_perm, Nat.cast_smul_eq_nsmul]
  rw [he] at h
  have hh := (oM a d).smul_mem (a.factorial : ℂ)⁻¹ h
  simpa [smul_smul, Nat.factorial_ne_zero] using hh

#check MvPolynomial.mkDerivation
#check MvPolynomial.mkDerivation_X
#check MvPolynomial.mkDerivationₛ
#check Derivation.leibniz_finset_prod
#check Derivation.leibniz_prod
#check Derivation.leibniz
#check Derivation.map_sum
#check Derivation.toLinearMap
#check Derivation.map_one_eq_zero
#check Submodule.mul_induction_on
#check Submodule.mul_induction_on'
#check Submodule.span_induction
#check Submodule.one_le
#check Submodule.one_eq_span
#check Submodule.mem_one
#check Submodule.pow_le_pow_right
#check Finset.mul_prod_erase
#check Finset.prod_update_of_mem
#check Finset.sdiff_singleton_eq_erase
#check Finset.sum_filter
#check Finset.sum_add_distrib
#check Finset.sum_ite_irrel
#check Submodule.sum_mem
#check Nat.cast_smul_eq_nsmul
#check Submodule.pow_subset_pow
#check Finset.prod_fn
#check LinearMap.map_smul
#check List.map_cons
#check Fintype.prod_equiv
#check Finset.sum_sub_distrib
#check Finset.mul_sum
#check Finset.sum_mul
#check Finset.prod_erase
#check Equiv.mulRight
#check Nat.cast_ne_zero.mpr



end Problem
