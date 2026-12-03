```lean
theorem twoBand_sparse_product {t u v : ℝ} (ht : -1 ≤ t) (ht' : t ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : u ≤ 1/2)
    (hx : u ≤ 1+t) (hy : v ≤ 1-t) :
    (1+t+2*|t|) * max 0 (u+v-(1+|t|)) ≤ u*v := by
  by_cases hd : u+v-(1+|t|) ≤ 0
  · rw [max_eq_left hd, mul_zero]
    exact mul_nonneg hu hv
  rw [max_eq_right (le_of_not_ge hd)]
  rcases le_total t 0 with ht0 | ht0
  · rw [abs_of_nonpos ht0]
    nlinarith only [mul_nonneg (show 0 ≤ 1-t-u by linarith) (sub_nonneg.mpr hy)]
  · rw [abs_of_nonneg ht0]
    nlinarith only [sq_nonneg t,
      mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ 1+3*t-v by linarith),
      mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ 1+3*t-1/2 by linarith)]

theorem twoBand_paired_kernel {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/8) (b : ℝ) :
    1/(1+s+2*|s+b|) + 1/(1-s+2*|b-s|) ≤ 1/(1+5*s) + 1/(1-s) := by
  have hp : 0 < 1-s := by linarith
  have hq : 0 < 1+5*s := by linarith
  have hmid (c : ℝ) (hc : -s ≤ c) (hc' : c ≤ s) :
      1/(1+3*s+2*c) + 1/(1+s-2*c) ≤ 1/(1+5*s) + 1/(1-s) := by
    have ha : 0 < 1+3*s+2*c := by linarith
    have hd : 0 < 1+s-2*c := by linarith
    have hprod : (1+5*s)*(1-s) ≤ (1+3*s+2*c)*(1+s-2*c) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hc') (show 0 ≤ 2*s+c by linarith)]
    rw [div_add_div _ _ ha.ne' hd.ne', div_add_div _ _ hq.ne' hp.ne']
    apply (div_le_div_iff₀ (mul_pos ha hd) (mul_pos hq hp)).2
    nlinarith only [mul_nonneg (show 0 ≤ 2+4*s by linarith) (sub_nonneg.mpr hprod)]
  by_cases hl : b < -s
  · have H := hmid (-s) le_rfl (by linarith)
    apply le_trans _ H
    apply add_le_add
    · exact one_div_le_one_div_of_le (by linarith) (by linarith [abs_nonneg (s+b)])
    · rw [abs_of_nonpos (show b-s ≤ 0 by linarith)]
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
  by_cases hr : s < b
  · have H := hmid s (by linarith) le_rfl
    apply le_trans _ H
    apply add_le_add
    · rw [abs_of_nonneg (show 0 ≤ s+b by linarith)]
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    · exact one_div_le_one_div_of_le (by linarith) (by linarith [abs_nonneg (b-s)])
  · rw [abs_of_nonneg (show 0 ≤ s+b by linarith), abs_of_nonpos (show b-s ≤ 0 by linarith)]
    convert hmid b (le_of_not_gt hl) (le_of_not_gt hr) using 1 <;> ring_nf
```
