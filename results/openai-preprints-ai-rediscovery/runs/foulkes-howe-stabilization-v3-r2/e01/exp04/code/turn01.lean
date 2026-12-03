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


#check MultilinearMap.mkPiAlgebra
#check MultilinearMap.mkPiAlgebra_apply
#check MultilinearMap.compLinearMap
#check MultilinearMap.codRestrict
#check MultilinearMap.toLinearMap
#check MultilinearMap.toLinearMap_apply
#check Submodule.span_induction
#check Submodule.span_le
#check Submodule.map_subtype_top
#check Submodule.dualAnnihilator
#check Submodule.dualAnnihilator_dualCoannihilator
#check Submodule.exists_le_ker_of_notMem
#check Submodule.exists_dual_map_eq_bot_of_notMem
#check Polynomial.funext
#check Polynomial.coeff_sum
#check Polynomial.coeff_C_mul_X_pow
#check Polynomial.eval_finsetSum
#check Fintype.prod_sum
#check Finset.sum_fiberwise
#check Equiv.Perm.prod_comp
#check Equiv.Perm.card_perm
#check Finset.strongInductionOn
#check Finset.induction_on
#check Function.update_self
#check Function.update_eq_self
#check Finset.prod_univ_succ
#check Pi.add_apply
#check smul_mul_assoc
#check mul_smul_comm
#check smul_pow
#check add_pow

private noncomputable def rpMonML (n : ℕ) (W : Type u) [AddCommGroup W] [Module ℂ W] :
    MultilinearMap ℂ (fun _ : Fin n => W) (SymPow n W) := by
  classical
  let m := (MultilinearMap.mkPiAlgebra ℂ (Fin n) (SymmetricAlgebra ℂ W)).compLinearMap
    (fun _ => SymmetricAlgebra.ι ℂ W)
  exact m.codRestrict (symPowSubmodule n W) (fun w => (symMonomial n W w).property)

private theorem rpMonML_apply (n : ℕ) (W : Type u) [AddCommGroup W] [Module ℂ W]
    (w : Fin n → W) : rpMonML n W w = symMonomial n W w := rfl



end Problem
