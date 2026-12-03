```lean
noncomputable def rectHalf (a b p q w : ℝ) : ℝ :=
  max 0 (min (min (1-2*w) a) ((1-2*w+a)/2-p*w) +
         min (min (1+2*w) b) ((1+2*w+b)/2-q*w) - (1+2*w))

noncomputable def rectCap (a b d w : ℝ) : ℝ :=
  max 0 (min (min a b) ((a+b)/2-d*w))

theorem rectHalf_le_cap (a b p q w : ℝ) (hw : 0 ≤ w) :
    rectHalf a b p q w ≤ rectCap a b (p+q+2) w := by
  unfold rectHalf rectCap
  apply max_le_max_left
  let r := min (min (1-2*w) a) ((1-2*w+a)/2-p*w)
  let s := min (min (1+2*w) b) ((1+2*w+b)/2-q*w)
  change r+s-(1+2*w) ≤ _
  have hr₁ : r ≤ 1-2*w := (min_le_left ..).trans (min_le_left ..)
  have hr₂ : r ≤ a := (min_le_left ..).trans (min_le_right ..)
  have hr₃ : r ≤ (1-2*w+a)/2-p*w := min_le_right .. 
  have hs₁ : s ≤ 1+2*w := (min_le_left ..).trans (min_le_left ..)
  have hs₂ : s ≤ b := (min_le_left ..).trans (min_le_right ..)
  have hs₃ : s ≤ (1+2*w+b)/2-q*w := min_le_right ..
  exact le_min (le_min (by linarith) (by linarith)) (by linarith)

#check intervalIntegral.integral_mono_interval
#check intervalIntegral.integral_mono_on
#check intervalIntegral.integral_add_adjacent_intervals
#check intervalIntegral.integral_congr
#check intervalIntegral.integral_const
#check intervalIntegral.integral_sub
#check intervalIntegral.integral_id
#check intervalIntegral.integral_const_mul
#check integral_id
#check Set.uIcc_of_le
#check Continuous.intervalIntegrable
```
