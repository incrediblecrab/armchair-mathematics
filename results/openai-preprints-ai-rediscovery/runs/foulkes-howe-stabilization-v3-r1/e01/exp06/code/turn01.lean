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


theorem answer_P_of_blueprint
    (canonical_existsUnique_model : ∀ a b : ℕ,
      ∃! μ : SymPow b (SymPow a (Fin a → ℂ)) →ₗ[ℂ] SymPow a (SymPow b (Fin a → ℂ)),
        IsCanonicalMap a b (Fin a → ℂ) μ)
    (canonical_existsUnique : ∀ (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
      [FiniteDimensional ℂ V],
      ∃! μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V), IsCanonicalMap a b V μ)
    (padded_mem_range : ∀ (a b : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
      (ha : 2 ≤ a) (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V)),
      IsCanonicalMap a b V μ → ∀ (x : Fin a → Fin b → V) (J S : Finset (Fin b)) (w : V),
        Disjoint J S → (a - 1) * J.card ≤ S.card →
        (∀ j : Fin b, j ∉ J → ∀ i i' : Fin a, x i j = x i' j) →
        (∀ j ∈ S, ∀ i : Fin a, x i j = w) →
        symMonomial a (SymPow b V) (fun i => symMonomial b V (x i)) ∈ LinearMap.range μ)
    (padded_monomials_span : ∀ (a b : ℕ), 2 ≤ a → a ^ 6 + 6 ≤ b →
      let V := Fin a → ℂ
      Submodule.span ℂ {z : SymPow a (SymPow b V) |
        ∃ (x : Fin a → Fin b → V) (J S : Finset (Fin b)) (w : V),
          Disjoint J S ∧ (a - 1) * J.card ≤ S.card ∧
          (∀ j : Fin b, j ∉ J → ∀ i i' : Fin a, x i j = x i' j) ∧
          (∀ j ∈ S, ∀ i : Fin a, x i j = w) ∧
          z = symMonomial a (SymPow b V) (fun i => symMonomial b V (x i))} = ⊤)
    (surjective_of_surjective_on_fin : ∀ (a b : ℕ)
      (μ₀ : SymPow b (SymPow a (Fin a → ℂ)) →ₗ[ℂ] SymPow a (SymPow b (Fin a → ℂ))),
      IsCanonicalMap a b (Fin a → ℂ) μ₀ → Function.Surjective μ₀ →
      ∀ (V : Type u) [AddCommGroup V] [Module ℂ V]
        (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V)),
        IsCanonicalMap a b V μ → Function.Surjective μ) :
    P.{u} := by
  refine ⟨6, ?_⟩
  intro V instA instM instF a b ha hb
  obtain ⟨μ₀, h₀, _⟩ := canonical_existsUnique_model a b
  obtain ⟨μ, hμ, huniq⟩ := canonical_existsUnique a b V
  have ht : (⊤ : Submodule ℂ (SymPow a (SymPow b (Fin a → ℂ)))) ≤ LinearMap.range μ₀ := by
    rw [← padded_monomials_span a b ha hb]
    apply Submodule.span_le.mpr
    rintro z ⟨x, J, S, w, hJS, hcard, hc, hw, rfl⟩
    exact padded_mem_range a b (Fin a → ℂ) ha μ₀ h₀ x J S w hJS hcard hc hw
  have hs₀ : Function.Surjective μ₀ := by
    intro y
    change y ∈ LinearMap.range μ₀
    exact ht (Submodule.mem_top)
  exact ⟨μ, hμ, surjective_of_surjective_on_fin a b μ₀ h₀ hs₀ V μ hμ, huniq⟩



end Problem
