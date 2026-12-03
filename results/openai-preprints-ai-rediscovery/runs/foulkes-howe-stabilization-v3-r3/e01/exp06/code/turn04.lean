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


theorem blueprint_exact_fiber_mem {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [AddCommGroup E] [Module ℂ E]
    (S : Submodule ℂ E) (D : ι → Finset κ) (q : ι → E)
    (h : ∀ s : Finset κ, (∑ i : ι with D i ⊆ s, q i) ∈ S) :
    ∀ s : Finset κ, (∑ i : ι with D i = s, q i) ∈ S := by
  classical
  intro s
  induction s using Finset.strongInductionOn with
  | h s ih =>
    let F (t : Finset κ) := ∑ i : ι with D i = t, q i
    have H : ∑ t ∈ s.powerset, F t = ∑ i : ι with D i ⊆ s, q i := by
      simp only [F, Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp [Finset.sum_ite_eq, Finset.mem_powerset]
    have hproper : ∑ t ∈ s.powerset.erase s, F t ∈ S := by
      apply Submodule.sum_mem
      intro t ht
      obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp ht
      exact ih t (ssubset_of_subset_of_ne (Finset.mem_powerset.mp hsub) hne)
    have hfull : ∑ t ∈ s.powerset, F t ∈ S := H ▸ h s
    have he := Finset.sum_erase_add (s := s.powerset) F (by simp : s ∈ s.powerset)
    have hdiff := S.sub_mem hfull hproper
    rw [← he, add_sub_cancel_left] at hdiff
    exact hdiff

#check Fintype.prod_sum
#check Finset.prod_ite_zero
#check MultilinearMap.map_sum
#check Fintype.sum_equiv
#check Equiv.ofBijective
#check Finite.surjective_iff_bijective
#check Equiv.prod_comp
#check Finset.sum_filter
#check Finset.sum_erase_add
#check SymmetricAlgebra.map
#check SymmetricAlgebra.lift
#check Fintype.linearCombination
#check Matrix.toLin'



end Problem
