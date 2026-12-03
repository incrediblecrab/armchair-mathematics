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


theorem canonicalFormula_of_card_le_one (a b : ℕ) (V : Type u)
    [AddCommGroup V] [Module ℂ V] (x : Fin a → Fin b → V)
    (J : Finset (Fin b)) (hJ : J.card ≤ 1)
    (hc : ∀ j : Fin b, j ∉ J → ∀ i i' : Fin a, x i j = x i' j) :
    canonicalFormula a b V (fun j i => x i j) =
      symMonomial a (SymPow b V) (fun i => symMonomial b V (x i)) := by
  classical
  let y := symMonomial a (SymPow b V) (fun i => symMonomial b V (x i))
  have ht (σ : Fin b → Equiv.Perm (Fin a)) :
      symMonomial a (SymPow b V)
        (fun i => symMonomial b V (fun j => x ((σ j) i) j)) = y := by
    have hex : ∃ π : Equiv.Perm (Fin a),
        ∀ i j, x ((σ j) i) j = x (π i) j := by
      by_cases h : J.Nonempty
      · obtain ⟨j₀, h₀⟩ := h
        refine ⟨σ j₀, ?_⟩
        intro i j
        by_cases hj : j ∈ J
        · have he : j = j₀ := by
            first
            | exact Finset.card_le_one.mp hJ j hj j₀ h₀
            | exact Finset.card_le_one.mp hJ hj h₀
            | by_contra hn
              have hs : ({j, j₀} : Finset (Fin b)) ⊆ J := by
                intro t ht
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl <;> assumption
              have hh := Finset.card_le_card hs
              simp [hn] at hh
              omega
          subst j
          rfl
        · exact hc j hj _ _
      · exact ⟨Equiv.refl _, fun i j => hc j (fun hj => h ⟨j, hj⟩) _ _⟩
    obtain ⟨π, hπ⟩ := hex
    have hr (i : Fin a) :
        symMonomial b V (fun j => x ((σ j) i) j) = symMonomial b V (x (π i)) :=
      congrArg (symMonomial b V) (funext (hπ i))
    apply Subtype.ext
    change (∏ i, SymmetricAlgebra.ι ℂ (SymPow b V)
      (symMonomial b V (fun j => x ((σ j) i) j))) =
        ∏ i, SymmetricAlgebra.ι ℂ (SymPow b V) (symMonomial b V (x i))
    exact Fintype.prod_equiv π _ _
      (fun i => congrArg (SymmetricAlgebra.ι ℂ (SymPow b V)) (hr i))
  have hN : Fintype.card (Fin b → Equiv.Perm (Fin a)) = a.factorial ^ b := by
    simp [Fintype.card_perm]
  have hn : (a.factorial ^ b : ℕ) • y = ((a.factorial : ℂ) ^ b) • y := by
    calc
      _ = ((a.factorial ^ b : ℕ) : ℂ) • y := by simp only [Nat.cast_smul_eq_nsmul]
      _ = _ := by rw [Nat.cast_pow]
  have hf : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
  change canonicalFormula a b V (fun j i => x i j) = y
  unfold canonicalFormula
  simp_rw [ht]
  rw [Finset.sum_const, Finset.card_univ, hN, hn, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero b hf), one_smul]

theorem padded_mem_range_of_card_le_one (a b : ℕ) (V : Type u)
    [AddCommGroup V] [Module ℂ V]
    (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V))
    (hμ : IsCanonicalMap a b V μ) (x : Fin a → Fin b → V)
    (J : Finset (Fin b)) (hJ : J.card ≤ 1)
    (hc : ∀ j : Fin b, j ∉ J → ∀ i i' : Fin a, x i j = x i' j) :
    symMonomial a (SymPow b V) (fun i => symMonomial b V (x i)) ∈ LinearMap.range μ :=
  ⟨_, (hμ (fun j i => x i j)).trans (canonicalFormula_of_card_le_one a b V x J hJ hc)⟩



end Problem
