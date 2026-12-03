import Mathlib

namespace Problem

def P : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H,
  ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M


open Set

theorem compact_of_uniform_prefix_approximation {H : Type}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (S : Set H) (hclosed : IsClosed S) (R : ℝ)
    (hR : ∀ x ∈ S, ‖x‖ ≤ R)
    (hprefix : ∀ δ : ℝ, 0 < δ → ∃ F : Submodule ℂ H,
      FiniteDimensional ℂ F ∧ ∀ x ∈ S, ∃ y : F, dist x (y : H) < δ) :
    IsCompact S := by
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨?_, hclosed.isComplete⟩
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨F, hF, happ⟩ := hprefix (ε / 2) (half_pos hε)
  letI : FiniteDimensional ℂ F := hF
  let K : Set H := F.subtypeL '' Metric.closedBall (0 : F) (R + ε / 2)
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : F) _).image F.subtypeL.continuous
  obtain ⟨t, ht, hcover⟩ :=
    Metric.totallyBounded_iff.mp hK.totallyBounded (ε / 2) (half_pos hε)
  refine ⟨t, ht, ?_⟩
  intro x hx
  obtain ⟨y, hy⟩ := happ x hx
  have hyK : (y : H) ∈ K := by
    refine ⟨y, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖(y : H)‖ ≤ _
    have htri := norm_add_le ((y : H) - x) x
    rw [sub_add_cancel] at htri
    rw [dist_comm, dist_eq_norm] at hy
    linarith [hR x hx]
  have hmem := hcover hyK
  simp only [Set.mem_iUnion] at hmem ⊢
  obtain ⟨z, hz, hyz⟩ := hmem
  refine ⟨z, hz, ?_⟩
  rw [Metric.mem_ball] at hyz ⊢
  linarith [dist_triangle x (y : H) z]



end Problem
