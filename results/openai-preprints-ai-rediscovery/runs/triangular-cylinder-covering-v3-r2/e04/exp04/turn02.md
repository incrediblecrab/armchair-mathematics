```lean
open scoped ENNReal

noncomputable def incidentCost (B : Set (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ((fun q : ℝ × ℝ => (q.1, q.1 * q.2)) ⁻¹' B).indicator
    (fun q => ENNReal.ofReal q.1) p

theorem incidentCost_measurable {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    Measurable (incidentCost B) := by
  apply Measurable.indicator
  · fun_prop
  · apply hB.preimage
    fun_prop

theorem incidentCost_integral {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    (∫⁻ p, incidentCost B p) ≤ volume B := by
  rw [Measure.volume_eq_prod ℝ ℝ, lintegral_prod _ (incidentCost_measurable hB).aemeasurable,
    Measure.prod_apply hB]
  apply lintegral_mono
  intro x
  let S := Prod.mk x ⁻¹' B
  have hS : MeasurableSet S := hB.preimage (by fun_prop)
  have he : (fun y : ℝ => incidentCost B (x,y)) =
      ((fun y : ℝ => x*y) ⁻¹' S).indicator (fun _ => ENNReal.ofReal x) := by
    funext y
    by_cases h : (x,x*y) ∈ B <;> simp [incidentCost, S, Set.indicator, h]
  rw [he, lintegral_indicator (hS.preimage (by fun_prop)), setLIntegral_const]
  change ENNReal.ofReal x * volume ((fun y : ℝ => x*y) ⁻¹' S) ≤ volume S
  by_cases hx : 0 < x
  · rw [Real.volume_preimage_mul_left (ne_of_gt hx), abs_of_pos (inv_pos.mpr hx),
      ← mul_assoc, ← ENNReal.ofReal_mul hx.le, mul_inv_cancel₀ (ne_of_gt hx)]
    simp
  · simp [ENNReal.ofReal_of_nonpos (le_of_not_gt hx)]

theorem incidentCost_integral_swap {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    (∫⁻ p : ℝ × ℝ, incidentCost B p.swap) ≤ volume B := by
  have he : (∫⁻ p : ℝ × ℝ, incidentCost B p.swap) = ∫⁻ p, incidentCost B p := by
    rw [Measure.volume_eq_prod ℝ ℝ, lintegral_prod_swap]
  rw [he]
  exact incidentCost_integral hB

theorem incidentSheet_height {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    max 0 (x+y-1) ≤ x*y ∧ x*y ≤ min x y := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  exact ⟨max_le (mul_nonneg hx0 hy0) (by nlinarith [mul_nonneg (sub_nonneg.mpr hx1)
    (sub_nonneg.mpr hy1)]), le_min (by nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hy1)])
    (by nlinarith [mul_nonneg hy0 (sub_nonneg.mpr hx1)])⟩

#check Measure.prod_prod
#check Measure.prod_apply
#check setLIntegral_const
#check lintegral_add_left
#check integral_Icc_eq_integral_Ioc
#check MeasureTheory.ae_restrict_mem
#check Continuous.integrableOn_Icc
#check Continuous.intervalIntegrable
#check intervalIntegral.integral_comp_sub_left
#check intervalIntegral.integral_sub
#check intervalIntegral.integral_const_mul
#check intervalIntegral.integral_congr
#check MeasureTheory.measure_prod_prod
#check measurableSet_le
```
