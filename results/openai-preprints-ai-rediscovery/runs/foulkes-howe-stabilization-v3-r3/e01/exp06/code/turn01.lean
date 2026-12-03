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


def BlueprintDiagonalSpan (a b : ℕ) : Prop :=
  let L (i : Fin a) (w : Fin a → ℂ) : MvPolynomial (Fin a × Fin a) ℂ :=
    ∑ t : Fin a, MvPolynomial.C (w t) * MvPolynomial.X (i, t)
  let N (w : Fin a → ℂ) := ∏ i : Fin a, L i w
  (∑ σ : Equiv.Perm (Fin a), ∏ i : Fin a,
      (MvPolynomial.X (i, σ i) : MvPolynomial (Fin a × Fin a) ℂ) ^ b) ∈
    Submodule.span ℂ (Set.range (fun w : Fin b → Fin a → ℂ =>
      ∏ j : Fin b, N (w j)))

theorem answer_P_of_blueprint
    (canonical_existsUnique :
      ∀ (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
        ∃! μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V),
          IsCanonicalMap a b V μ)
    (surjective_of_diagonal_span :
      ∀ (a b : ℕ), BlueprintDiagonalSpan a b →
        ∀ (V : Type u) [AddCommGroup V] [Module ℂ V]
          (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V)),
          IsCanonicalMap a b V μ → Function.Surjective μ)
    (diagonal_span_of_large :
      ∀ (a b : ℕ), 2 ≤ a → a ^ 5 ≤ b → BlueprintDiagonalSpan a b) :
    P.{u} := by
  refine ⟨5, ?_⟩
  intro V instA instM instF a b ha hb
  obtain ⟨μ, hμ, hu⟩ := canonical_existsUnique a b V
  have hd := diagonal_span_of_large a b ha (by omega)
  exact ⟨μ, hμ, surjective_of_diagonal_span a b hd V μ hμ, hu⟩



end Problem
