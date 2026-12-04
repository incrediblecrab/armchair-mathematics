```lean
open MeasureTheory Set
open scoped ENNReal

theorem cylinder_cutoff_gradient {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {χ : E → ℝ} {w : E → V} {x : E}
    (hc : DifferentiableAt ℝ χ x) (hw : DifferentiableAt ℝ w x) (hχ : ‖χ x‖ ≤ 1) :
    ‖fderiv ℝ (χ • w) x‖ ^ 2 ≤ 2 * ‖fderiv ℝ w x‖ ^ 2 +
      2 * (‖fderiv ℝ χ x‖ * ‖w x‖) ^ 2 := by
  have he : ‖(fderiv ℝ χ x).smulRight (w x)‖ ≤ ‖fderiv ℝ χ x‖ * ‖w x‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro y
    rw [ContinuousLinearMap.smulRight_apply, norm_smul]
    calc
      _ ≤ (‖fderiv ℝ χ x‖ * ‖y‖) * ‖w x‖ :=
        mul_le_mul_of_nonneg_right ((fderiv ℝ χ x).le_opNorm y) (norm_nonneg _)
      _ = _ := by ring
  have hsum : ‖fderiv ℝ (χ • w) x‖ ≤ ‖fderiv ℝ w x‖ + ‖fderiv ℝ χ x‖ * ‖w x‖ := by
    rw [fderiv_smul hc hw]
    refine (norm_add_le _ _).trans (add_le_add ?_ he)
    rw [norm_smul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hχ (norm_nonneg (fderiv ℝ w x))
  exact (pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans (by
    nlinarith only [sq_nonneg (‖fderiv ℝ w x‖ - ‖fderiv ℝ χ x‖ * ‖w x‖)])

theorem cylinder_envelope_cubic {X T V : Type*}
    [MeasurableSpace X] [MeasurableSpace T] [NormedAddCommGroup V]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure T} [SFinite ν]
    {g : X × T → V} {F : T → ℝ}
    (hg : AEStronglyMeasurable g (μ.prod ν)) (hF : Integrable (fun t => F t ^ 3) ν)
    (hbound : ∀ᵐ z ∂μ.prod ν, ‖g z‖ ≤ F z.2) :
    Integrable (fun z => ‖g z‖ ^ 3) (μ.prod ν) ∧
      (∫ z, ‖g z‖ ^ 3 ∂μ.prod ν) ≤ (μ univ).toReal * ∫ t, F t ^ 3 ∂ν := by
  have hmajor : Integrable (fun z : X × T => (1:ℝ) * F z.2 ^ 3) (μ.prod ν) :=
    (integrable_const (μ := μ) (1:ℝ)).mul_prod hF
  have hle : ∀ᵐ z ∂μ.prod ν, ‖g z‖ ^ 3 ≤ 1 * F z.2 ^ 3 := by
    filter_upwards [hbound] with z hz
    simpa only [one_mul] using pow_le_pow_left₀ (norm_nonneg _) hz 3
  have hgi : Integrable (fun z => ‖g z‖ ^ 3) (μ.prod ν) := by
    apply hmajor.mono' (hg.norm.pow 3)
    filter_upwards [hle] with z hz
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)] using hz
  refine ⟨hgi, (integral_mono_ae hgi hmajor hle).trans_eq ?_⟩
  rw [integral_prod_mul (fun _ : X => (1:ℝ)) (fun t => F t ^ 3)]
  simp [Measure.real]

theorem cylinder_ball_volume (x : EuclideanSpace ℝ (Fin 3)) {s : ℝ} (hs : 0 ≤ s) :
    (volume (Metric.ball x s)).toReal =
      s^3 * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal := by
  rw [Measure.addHaar_ball volume x hs, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp

#check Integrable.mul_prod
#check integral_const
#check ENNReal.toReal_div
#check ENNReal.ofReal_div_of_pos
#check AEStronglyMeasurable.pow
#check Real.volume_Ioo
```
