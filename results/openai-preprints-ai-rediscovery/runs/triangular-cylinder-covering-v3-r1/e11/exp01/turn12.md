```lean
theorem sweep_slice_mass_integral (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hs : A+B=2) :
    (∫ t : ℝ in 0..1, min (t/A) ((1-t)/B)) = 1/4 := by
  let f := fun t : ℝ => min (t/A) ((1-t)/B)
  have hc : Continuous f := by dsimp only [f]; fun_prop
  have h₀ : 0 ≤ A/2 := by positivity
  have h₁ : A/2 ≤ 1 := by linarith
  have cross (t : ℝ) : t/A ≤ (1-t)/B ↔ t ≤ A/2 := by
    rw [div_le_div_iff₀ hA hB]
    have H : t*(A+B) = t*2 := congrArg (fun z : ℝ => t*z) hs
    constructor <;> intro h <;> linarith only [H,h]
  change (∫ t : ℝ in 0..1, f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (A/2)) (hc.intervalIntegrable (A/2) 1)]
  have left : (∫ t : ℝ in 0..A/2, f t) = ∫ t : ℝ in 0..A/2, t/A := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le h₀] at ht
    exact min_eq_left ((cross t).mpr ht.2)
  have right : (∫ t : ℝ in A/2..1, f t) = ∫ t : ℝ in A/2..1, (1-t)/B := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le h₁] at ht
    apply min_eq_right
    rw [div_le_div_iff₀ hB hA]
    have H : t*(A+B) = t*2 := congrArg (fun z : ℝ => t*z) hs
    linarith only [ht.1,H]
  rw [left,right,intervalIntegral.integral_div,intervalIntegral.integral_div,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (continuous_id.intervalIntegrable _ _),intervalIntegral.integral_const,
    integral_id,integral_id]
  simp only [smul_eq_mul,mul_one]
  rw [show B=2-A by linarith only [hs]]
  have hn : 2-A ≠ 0 := by linarith only [hs,hB]
  field_simp [hA.ne',hn] <;> ring

#check Real.hasDerivAt_arcsin
#check Real.continuous_arcsin
#check intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
#check intervalIntegral.integral_eq_sub_of_hasDerivAt_of_nonneg
#check intervalIntegral.integral_comp_add_right
#check intervalIntegral.integral_comp_mul_left
#check intervalIntegral.integral_congr_ae
#check MeasureTheory.integral_Ioo_eq_integral_Ioc
#check intervalIntegral.integral_of_le
#find (∫ x : ℝ in (-1)..1, (Real.sqrt (1-x^2))⁻¹) = _
#find IntervalIntegrable (fun x : ℝ => (Real.sqrt (1-x^2))⁻¹) volume _ _
```
