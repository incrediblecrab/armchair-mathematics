import Mathlib

namespace Problem

def P : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H,
  ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M


open Set

theorem finite_stage_gap_stable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (F : Submodule ℂ (H →L[ℂ] H)) [FiniteDimensional ℂ F] (e x : H)
    (hinj : ∀ A : F, (A : H →L[ℂ] H) x = 0 → A = 0)
    {c : ℝ} (hc : 0 < c) (hgap : ∀ A : F, c ≤ ‖e - (A : H →L[ℂ] H) x‖) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : H, ‖y - x‖ < δ →
      ∀ A : F, c / 2 ≤ ‖e - (A : H →L[ℂ] H) y‖ := by
  classical
  let f (A : F) : ℝ := ‖(A : H →L[ℂ] H) x‖
  let u (A : F) : F := (‖A‖ : ℂ)⁻¹ • A
  have hu (A : F) (hA : A ≠ 0) : u A ∈ Metric.sphere (0 : F) 1 := by
    simp [u, Metric.mem_sphere, norm_smul, norm_ne_zero_iff.mpr hA]
  have hcoerc : ∃ k : ℝ, 0 < k ∧ ∀ A : F, k * ‖A‖ ≤ f A := by
    by_cases hs : (Metric.sphere (0 : F) 1).Nonempty
    · have hf : Continuous f := by
        dsimp [f]
        fun_prop
      obtain ⟨B, hB, hmin⟩ :=
        (isCompact_sphere (0 : F) 1).exists_isMinOn hs hf.continuousOn
      have hp : 0 < f B := norm_pos_iff.mpr fun hz => by
        have hb := hinj B hz
        simpa [hb, Metric.mem_sphere] using hB
      refine ⟨f B, hp, fun A => ?_⟩
      by_cases hA : A = 0
      · simp [hA, f]
      have hm : f B ≤ f (u A) := by
        first
        | exact hmin (hu A hA)
        | exact hmin _ (hu A hA)
        | exact hmin.le (hu A hA)
        | exact (isMinOn_iff.mp hmin) _ (hu A hA)
      change f B ≤ ‖(‖A‖ : ℂ)⁻¹ • ((A : H →L[ℂ] H) x)‖ at hm
      apply (le_div_iff₀ (norm_pos_iff.mpr hA)).mp
      simpa [f, norm_smul, inv_mul_eq_div] using hm
    · refine ⟨1, zero_lt_one, fun A => ?_⟩
      by_cases hA : A = 0
      · simp [hA, f]
      · exact (hs ⟨u A, hu A hA⟩).elim
  obtain ⟨k, hk, hlow⟩ := hcoerc
  have hL : 0 < ‖e‖ + c := add_pos_of_nonneg_of_pos (norm_nonneg _) hc
  have hd : 0 < 2 * (‖e‖ + c) := by positivity
  refine ⟨c * k / (2 * (‖e‖ + c)), div_pos (mul_pos hc hk) hd, ?_⟩
  intro y hy A
  let a : H →L[ℂ] H := A
  have hg : c ≤ ‖e - a x‖ := hgap A
  have hl : k * ‖A‖ ≤ ‖e‖ + ‖e - a x‖ := calc
    _ ≤ ‖a x‖ := hlow A
    _ = ‖e - (e - a x)‖ := by rw [sub_sub_cancel]
    _ ≤ _ := norm_sub_le _ _
  have ht : c * (k * ‖A‖) ≤ (‖e‖ + c) * ‖e - a x‖ := by
    nlinarith only [mul_le_mul_of_nonneg_left hl hc.le,
      mul_le_mul_of_nonneg_left hg (norm_nonneg e)]
  have hm : ‖a y - a x‖ ≤ ‖A‖ * (c * k / (2 * (‖e‖ + c))) := calc
    _ = ‖a (y - x)‖ := by rw [map_sub]
    _ ≤ ‖A‖ * ‖y - x‖ := a.le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_left hy.le (norm_nonneg _)
  rw [← mul_div_assoc] at hm
  have hm' := (le_div_iff₀ hd).mp hm
  have hdist : ‖a y - a x‖ * 2 ≤ ‖e - a x‖ := by
    apply (mul_le_mul_iff_left₀ hL).mp
    nlinarith only [hm', ht]
  have htri := norm_add_le (e - a y) (a y - a x)
  rw [sub_add_sub_cancel] at htri
  change c / 2 ≤ ‖e - a y‖
  linarith only [hg, hdist, htri]



end Problem
