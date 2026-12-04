```lean
open MeasureTheory Set ContDiff

private abbrev NormalizationSpace := EuclideanSpace ℝ (Fin 3)

theorem normalization_init_memLp {u : NormalizationSpace → NormalizationSpace}
    (hu : AdmissibleInit u) : MemLp u 2 := by
  obtain ⟨C, hC⟩ := hu.decay 0 3
  have hw : Integrable (fun x : NormalizationSpace => (1 + ‖x‖) ^ (-(6 : ℝ))) :=
    integrable_one_add_norm (by norm_num [NormalizationSpace])
  apply (memLp_two_iff_integrable_sq_norm hu.smooth.continuous.aestronglyMeasurable).2
  apply (hw.const_mul ((max C 0)^2)).mono' (hu.smooth.continuous.norm.pow 2).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  have h : ‖u x‖ ≤ C / (1 + ‖x‖) ^ (3 : ℝ) := by simpa using hC x
  rw [Real.rpow_ofNat] at h
  have h' := h.trans (div_le_div_of_nonneg_right (le_max_left C 0)
    (show 0 ≤ (1 + ‖x‖)^3 by positivity))
  change ‖‖u x‖ ^ 2‖ ≤ (max C 0)^2 * (1 + ‖x‖) ^ (-(6 : ℝ))
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_neg (by positivity), Real.rpow_ofNat]
  calc
    ‖u x‖ ^ 2 ≤ (max C 0 / (1 + ‖x‖)^3)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) h' 2
    _ = _ := by rw [div_pow, ← pow_mul]; rfl

theorem normalization_choose_dilation (ν D : ℝ) (hν : 0 < ν) :
    ∃ b : ℝ, 0 < b ∧ D / (ν * Real.sqrt b) ≤ 1 := by
  let c := 1 + |D| / ν
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c^2, by positivity, ?_⟩
  rw [Real.sqrt_sq hc.le, div_le_one (mul_pos hν hc)]
  have he : ν * c = ν + |D| := by
    dsimp [c]
    field_simp
    <;> ring
  rw [he]
  linarith [le_abs_self D]

#check MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm
#check MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal
#check Measurable.lintegral_prod_right'
#check Measurable.lintegral_prod_right
#check MeasureTheory.integrableOn_Ioi_rpow_of_lt
#check integral_Ioi_rpow_of_lt
#check MeasureTheory.integral_comp_smul
#check MeasureTheory.Measure.addHaar_preimage_smul
#check MeasureTheory.Measure.addHaar_image_smul
#check MeasureTheory.Measure.map_addHaar_smul
#check MeasureTheory.eLpNorm_comp_measurePreserving
#check MeasureTheory.eLpNorm_map_measure
#check MeasureTheory.eLpNorm_smul_measure_of_ne_zero
#check MeasureTheory.eLpNorm_const_smul
#check MeasureTheory.integral_comp_mul_left_Ioi
#check MeasureTheory.integral_comp_mul_left
#check MeasureTheory.IntegrableOn.comp_tendsto
```
