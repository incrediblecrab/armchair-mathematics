import Mathlib

namespace Problem

def P : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H,
  ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M


open Set

theorem invariant_of_polynomial_gap {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (e x : H) (hx : x ≠ 0) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ p : Polynomial ℂ, c ≤ ‖e - (Polynomial.aeval T p) x‖) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ z ∈ M, T z ∈ M := by
  let O : Submodule ℂ H := {
    carrier := Set.range fun p : Polynomial ℂ => (Polynomial.aeval T p) x
    zero_mem' := ⟨0, by simp⟩
    add_mem' := by
      rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
      exact ⟨p + q, by simp⟩
    smul_mem' := by
      rintro a _ ⟨p, rfl⟩
      exact ⟨a • p, by simp⟩ }
  have hxO : x ∈ O := ⟨1, by simp⟩
  have hxM : x ∈ O.topologicalClosure := subset_closure hxO
  have hmap : Set.MapsTo T (O : Set H) (O : Set H) := by
    rintro _ ⟨p, rfl⟩
    exact ⟨Polynomial.X * p, by simp⟩
  have hclosed : IsClosed {z : H | c ≤ ‖e - z‖} :=
    isClosed_le continuous_const (continuous_const.sub continuous_id).norm
  have hsub : (O : Set H) ⊆ {z : H | c ≤ ‖e - z‖} := by
    rintro _ ⟨p, rfl⟩
    exact hgap p
  refine ⟨O.topologicalClosure, isClosed_closure, ?_, ?_, hmap.closure T.continuous⟩
  · intro h
    rw [h] at hxM
    exact hx hxM
  · intro h
    have he : e ∈ O.topologicalClosure := by rw [h]; trivial
    have hbad : c ≤ ‖e - e‖ := closure_minimal hsub hclosed he
    simpa using (not_le_of_gt hc) (by simpa using hbad)

#check Metric.totallyBounded_iff
#check isCompact_iff_totallyBounded_isComplete
#check Metric.totallyBounded_iff_finite_isCover
#check HilbertBasis.hasSum_repr
#check HilbertBasis.sum_repr
#check lp.hasSum_norm
#check lp.norm_rpow_eq_tsum



end Problem
