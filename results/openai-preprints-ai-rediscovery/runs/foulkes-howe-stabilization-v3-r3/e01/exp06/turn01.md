```lean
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
```
