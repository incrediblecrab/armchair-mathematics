```lean
open MeasureTheory

-- Keep the viscous threshold when converting a spatial overlap estimate
-- S ≤ K √(AD) into a bound for the exposure. Take c = 1 - ε.
theorem overlap_exposure_with_threshold {A D S K c : ℝ}
    (hA : 0 < A) (hD : 0 < D) (hs : S ≤ K * Real.sqrt (A * D)) :
    (max (S - c * D) 0)^2 / (A * D) ≤
      (max (K - c * Real.sqrt (D / A)) 0)^2 := by
  have hp := mul_pos hA hD
  have hr : Real.sqrt (D / A) * Real.sqrt (A * D) = D := by
    rw [← Real.sqrt_mul (div_nonneg hD.le hA.le)]
    have he : D / A * (A * D) = D^2 := by field_simp
    rw [he, Real.sqrt_sq hD.le]
  have hb : max (S - c * D) 0 ≤
      max (K - c * Real.sqrt (D / A)) 0 * Real.sqrt (A * D) := by
    apply max_le
    · calc
        S - c * D ≤ (K - c * Real.sqrt (D / A)) * Real.sqrt (A * D) := by
          rw [sub_mul, mul_assoc, hr]
          exact sub_le_sub_right hs _
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    · exact mul_nonneg (le_max_right _ _) (Real.sqrt_nonneg _)
  apply (div_le_iff₀ hp).2
  calc
    _ ≤ (max (K - c * Real.sqrt (D / A)) 0 * Real.sqrt (A * D))^2 :=
      pow_le_pow_left₀ (le_max_right _ _) hb 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hp.le]

-- For the spatial estimate, split x = (z,y) into one axial and two
-- transverse coordinates. On each plane the Hölder exponents for g,u,h
-- are 2,4,4; the goal is to charge the largest plane integral of g²
-- rather than the whole volume of a long transfer region.
#check MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
#check MeasureTheory.memLp_two_iff_integrable_sq_norm
#check MeasureTheory.MemLp.integrable_mul
```
