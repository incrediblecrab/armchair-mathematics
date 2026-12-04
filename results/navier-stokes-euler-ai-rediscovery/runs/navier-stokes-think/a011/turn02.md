```lean
open MeasureTheory Metric Set

local notation "V₃" => EuclideanSpace ℝ (Fin 3)

theorem truncated_pressure_kernel_mass (R : ℝ) (hR : 0 < R) :
    let H := fun z : V₃ =>
      if 0 < ‖z‖ ∧ ‖z‖ ≤ R then (R * ‖z‖ ^ 2)⁻¹ else 0
    Integrable H ∧ (∫ z, H z) = 3 * (volume : Measure V₃).real (ball 0 1) := by
  classical
  let h := fun r : ℝ => if 0 < r ∧ r ≤ R then (R * r ^ 2)⁻¹ else 0
  change Integrable (fun z : V₃ => h ‖z‖) ∧
    (∫ z : V₃, h ‖z‖) = 3 * (volume : Measure V₃).real (ball 0 1)
  have cancel : (fun r : ℝ => r ^ 2 * h r) =
      (Ioc (0 : ℝ) R).indicator (fun _ => R⁻¹) := by
    funext r
    by_cases hr : r ∈ Ioc (0 : ℝ) R
    · rw [indicator_of_mem hr]
      simp only [h, if_pos (show 0 < r ∧ r ≤ R from hr)]
      field_simp [hr.1.ne', hR.ne']
    · rw [indicator_of_notMem hr]
      simp [h, show ¬ (0 < r ∧ r ≤ R) from hr]
  have radial : (∫ r in Ioi (0 : ℝ), r ^ 2 * h r) = 1 := by
    have hs : Ioc (0 : ℝ) R ⊆ Ioi 0 := fun _ hr => hr.1
    rw [cancel, setIntegral_indicator measurableSet_Ioc]
    simp [inter_eq_right.mpr hs, inter_eq_left.mpr hs, Measure.real,
      Real.volume_Ioc, hR.le, hR.ne']
  have radial' : (∫ r in Ioi (0 : ℝ), h r * r ^ 2) = 1 := by
    simpa only [mul_comm] using radial
  have dim3 : Module.finrank ℝ V₃ = 3 := by simp
  have mass : (∫ z : V₃, h ‖z‖) = 3 * (volume : Measure V₃).real (ball 0 1) := by
    rw [integral_fun_norm_addHaar]
    norm_num [dim3, smul_eq_mul, nsmul_eq_mul, radial, radial'] <;> ring
  refine ⟨?_, mass⟩
  have hvol : 0 < (volume : Measure V₃).real (ball 0 1) := by
    apply ENNReal.toReal_pos
    · exact (isOpen_ball.measure_pos volume ⟨0, by simp⟩).ne'
    · exact (lt_of_le_of_lt (measure_mono ball_subset_closedBall)
        (isCompact_closedBall (0 : V₃) 1).measure_lt_top).ne
  by_contra hn
  rw [integral_undef hn] at mass
  linarith
```
