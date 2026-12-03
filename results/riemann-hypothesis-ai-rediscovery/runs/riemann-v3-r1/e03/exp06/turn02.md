```lean
noncomputable def shiftedLiToy (w : ℂ) : ℂ :=
  (1 + 4 * w ^ 2) * (1 + w ^ 2 / 4) / (1 - w) ^ 4

theorem shiftedLiToy_disk_bound {w : ℂ} (hw : ‖w‖ ≤ 3 / 4) :
    ‖shiftedLiToy w‖ ≤ 949 := by
  have hw2 := pow_le_pow_left₀ (norm_nonneg w) hw 2
  have hd : (1 / 4 : ℝ) ≤ ‖1 - w‖ := by
    have h := norm_add_le (1 - w) w
    rw [sub_add_cancel, norm_one] at h
    linarith
  have ha : ‖1 + 4 * w ^ 2‖ ≤ 13 / 4 := by
    have h := norm_add_le (1 : ℂ) (4 * w ^ 2)
    norm_num [norm_mul, norm_pow] at h
    linarith
  have hb : ‖1 + w ^ 2 / 4‖ ≤ 73 / 64 := by
    have h := norm_add_le (1 : ℂ) (w ^ 2 / 4)
    norm_num [norm_div, norm_pow] at h
    linarith
  have hprod := mul_le_mul ha hb (norm_nonneg _) (by norm_num)
  have hd4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) hd 4
  have hpos : 0 < ‖1 - w‖ ^ 4 := pow_pos (by linarith) _
  rw [shiftedLiToy, norm_div, norm_mul, norm_pow, div_le_iff₀ hpos]
  linarith only [hprod, hd4]

theorem shiftedLiToy_attainment_and_zero :
    shiftedLiToy (3 / 4) = 949 ∧ shiftedLiToy (Complex.I / 2) = 0 := by
  constructor <;> norm_num [shiftedLiToy, div_pow, Complex.I_sq]

private theorem shiftedLiToy_denom {w : ℂ} (hb : 1 + w ^ 2 / 4 ≠ 0) :
    4 + w ^ 2 ≠ 0 := by
  intro h
  apply hb
  linear_combination (1 / 4 : ℂ) * h

theorem shiftedLiToy_logDeriv {w : ℂ} (hd : 1 - w ≠ 0)
    (ha : 1 + 4 * w ^ 2 ≠ 0) (hb : 1 + w ^ 2 / 4 ≠ 0) :
    deriv shiftedLiToy w / shiftedLiToy w =
      4 / (1 - w) + 8 * w / (1 + 4 * w ^ 2) + (w / 2) / (1 + w ^ 2 / 4) := by
  have A := (hasDerivAt_const w (1 : ℂ)).add
    (((hasDerivAt_id w).pow 2).const_mul (4 : ℂ))
  have B := (hasDerivAt_const w (1 : ℂ)).add
    (((hasDerivAt_id w).pow 2).div_const (4 : ℂ))
  have D := ((hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id w)).pow 4
  have h := ((A.mul B).div D (pow_ne_zero 4 hd)).deriv
  change deriv shiftedLiToy w = _ at h
  simp only [Pi.pow_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq] at h
  have h4 := shiftedLiToy_denom hb
  rw [h, shiftedLiToy, show 1 + w ^ 2 / 4 = (4 + w ^ 2) / 4 by ring]
  field_simp [hd, ha, h4] <;> ring

theorem shiftedLiToy_order_twelve {w : ℂ} (hd : 1 - w ≠ 0)
    (ha : 1 + 4 * w ^ 2 ≠ 0) (hb : 1 + w ^ 2 / 4 ≠ 0) :
    deriv shiftedLiToy w / shiftedLiToy w =
      4 * (∑ k ∈ Finset.range 11, w ^ k) +
      8 * w * (∑ k ∈ Finset.range 5, (-4 * w ^ 2) ^ k) +
      (w / 2) * (∑ k ∈ Finset.range 5, (-(w ^ 2 / 4)) ^ k) +
      (4 - 2 * (2 ^ 12 + 1 / 2 ^ 12)) * w ^ 11 +
      w ^ 12 * (4 / (1 - w) + 8 * w * 4 ^ 6 / (1 + 4 * w ^ 2) +
        (w / 2) * (1 / 4) ^ 6 / (1 + w ^ 2 / 4)) := by
  have h4 := shiftedLiToy_denom hb
  rw [shiftedLiToy_logDeriv hd ha hb, show 1 + w ^ 2 / 4 = (4 + w ^ 2) / 4 by ring]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  field_simp [hd, ha, h4] <;> ring

theorem shiftedLiToy_strict_violation :
    192 < (3 / 4 : ℝ) ^ 12 * |4 - 2 * (2 ^ 12 + 1 / 2 ^ 12 : ℝ)| ∧
      24 * Real.log 949 < 192 := by
  constructor
  · norm_num
  · have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4 + 1)
        (Real.add_one_le_exp (1 / 4 : ℝ)) 32
    have he : Real.exp 8 = (Real.exp (1 / 4)) ^ 32 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hl : Real.log 949 < 8 := (Real.log_lt_iff_lt_exp (by norm_num)).2 (by
      rw [he]
      linarith only [h])
    linarith

open Complex Real MeasureTheory Metric Set
open scoped Interval

#check circleAverage
#find _ → circleAverage _ _ _ = _
#find ‖circleAverage _ _ _‖ ≤ _
#check cauchyPowerSeries
#check HasFPowerSeriesOnBall.hasSum
#check circleMap
#check fourierCoeff
#check integral_exp_mul_complex
#check Complex.norm_exp
#find DifferentiableOn ℂ _ (ball _ _) → ∃ _, _
```
