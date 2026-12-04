```lean
theorem spline_arch_point {β v d : ℝ} (hβ : 1/2 ≤ β)
    (hv : 0 ≤ v) (hL : v ≤ Real.log 6) (hd : |d| ≤ 1)
    (hh : Real.log 6 / 2 ≤ v → |d| ≤ 1/2) :
    (if v ≤ Real.log 2 then v/2 else if v ≤ Real.log 3 then 0 else -v/2) ≤
      Real.exp (-v) + Real.exp (-β*v) * (Real.exp v - 2) * d := by
  let x := Real.exp (v/2)
  let y := Real.exp (-v/2)
  let a := Real.exp (-β*v) * d
  have hy : 0 ≤ y := (Real.exp_pos _).le
  have hxy : y*x = 1 := by
    dsimp [y,x]
    rw [← Real.exp_add, show -v/2 + v/2 = 0 by ring, Real.exp_zero]
  have hxx : x^2 = Real.exp v := by
    dsimp [x]
    rw [pow_two, ← Real.exp_add, show v/2 + v/2 = v by ring]
  have hyy : y^2 = Real.exp (-v) := by
    dsimp [y]
    rw [pow_two, ← Real.exp_add, show -v/2 + -v/2 = -v by ring]
  have hid : y*(Real.exp v - 2) = x-2*y := by
    rw [← hxx]
    linear_combination x*hxy
  have ha (b : ℝ) (hb : |d| ≤ b) : |a| ≤ y*b := by
    dsimp only [a]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul _ hb (abs_nonneg _) hy
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hβ) hv]
  have ha1 : |a| ≤ y := by simpa using ha 1 hd
  have he : Real.exp (-v) + Real.exp (-β*v) * (Real.exp v-2) * d =
      y^2 + a*(Real.exp v-2) := by rw [hyy]; dsimp only [a]; ring
  rw [he]
  by_cases h2 : v ≤ Real.log 2
  · rw [if_pos h2]
    have h := Real.exp_le_exp.mpr h2
    rw [Real.exp_log (by norm_num : (0:ℝ) < 2)] at h
    have H := mul_le_mul_of_nonpos_right (abs_le.mp ha1).2 (sub_nonpos.mpr h)
    have hx : 1 + v/2 ≤ x := by linarith only [Real.add_one_le_exp (v/2)]
    linarith only [hid, H, sq_nonneg (y-1), hx]
  · rw [if_neg h2]
    have ht : 2 ≤ Real.exp v := by
      simpa only [Real.exp_log (by norm_num : (0:ℝ) < 2)] using
        Real.exp_le_exp.mpr (le_of_not_ge h2)
    by_cases h3 : v ≤ Real.log 3
    · rw [if_pos h3]
      have ht3 := Real.exp_le_exp.mpr h3
      rw [Real.exp_log (by norm_num : (0:ℝ) < 3)] at ht3
      have hx2 : x ≤ 2 := by nlinarith only [hxx, ht3, sq_nonneg (x-2)]
      have hy2 : 1/2 ≤ y := by
        linarith only [hxy, mul_le_mul_of_nonneg_left hx2 hy]
      by_cases hm : Real.log 6 / 2 ≤ v
      · have hb := (abs_le.mp (ha _ (hh hm))).1
        have H := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr ht)
        nlinarith only [H, mul_nonneg hy (sub_nonneg.mpr hy2),
          mul_nonneg hy (sub_nonneg.mpr ht3)]
      · have hl := Real.exp_le_exp.mpr (show v+v ≤ Real.log 6 by linarith)
        rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 6)] at hl
        have ht5 : Real.exp v ≤ 5/2 := by nlinarith only [hl, sq_nonneg (Real.exp v-5/2)]
        have H := mul_le_mul_of_nonneg_right (abs_le.mp ha1).1 (sub_nonneg.mpr ht)
        nlinarith only [H, mul_nonneg hy (show 0 ≤ y-(Real.exp v-2) by linarith)]
    · rw [if_neg h3]
      have hlog : Real.log 6 / 2 ≤ Real.log 3 := by
        have h : Real.log 6 ≤ Real.log (3*3) :=
          Real.log_le_log (by norm_num) (by norm_num)
        rw [Real.log_mul (by norm_num) (by norm_num)] at h
        linarith
      have H := mul_le_mul_of_nonneg_right
        (abs_le.mp (ha _ (hh (hlog.trans (le_of_not_ge h3))))).1 (sub_nonneg.mpr ht)
      have ht6 := Real.exp_le_exp.mpr hL
      rw [Real.exp_log (by norm_num : (0:ℝ) < 6)] at ht6
      have hx5 : x ≤ 5/2 := by nlinarith only [hxx, ht6, sq_nonneg (x-5/2)]
      have hlog2 : 1/2 ≤ Real.log 2 := by
        have h := Real.add_one_le_exp (-Real.log 2)
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)] at h
        linarith
      have hj := Real.add_one_le_exp (Real.log 2 + -v/2)
      rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)] at hj
      change Real.log 2 + -v/2 + 1 ≤ 2*y at hj
      linarith only [hj, hlog2, hx5, sq_nonneg (y-1/2), hid, H]
```
