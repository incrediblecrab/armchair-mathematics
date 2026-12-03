```lean
open scoped Interval

private noncomputable def faceShortfall (p x : ℝ) : ℝ := max (1 - x / p) 0

-- A pointwise minorant requiring only the one-dimensional marginals of x and y.
theorem faceRoof_minorant (a x y : ℝ) (ha : 0 < a) :
    1 - faceShortfall (1-a) x -
        (faceShortfall a (1-x) + faceShortfall a (1-y))/2 ≤
      min (x/(1-a)) ((2-x-y)/(2*a)) := by
  have h (p v : ℝ) : 1-v/p ≤ faceShortfall p v := le_max_left _ _
  have hn (p v : ℝ) : 0 ≤ faceShortfall p v := le_max_right _ _
  have hid : (2-x-y)/(2*a) = ((1-x)/a + (1-y)/a)/2 := by
    field_simp [ne_of_gt ha] <;> ring
  rw [hid]
  apply le_min
  · linarith only [h (1-a) x, hn a (1-x), hn a (1-y)]
  · linarith only [hn (1-a) x, h a (1-x), h a (1-y)]

theorem faceShortfall_mean (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) :
    (∫ x in (0:ℝ)..1, faceShortfall p x) = p/2 := by
  have hc : Continuous (faceShortfall p) := by
    unfold faceShortfall
    fun_prop
  have hL : (∫ x in (0:ℝ)..p, faceShortfall p x) =
      ∫ x in (0:ℝ)..p, (1 - x/p) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hp.le] at hx
    exact max_eq_left (sub_nonneg.mpr ((div_le_one hp).mpr hx.2))
  have hR : (∫ x in p..1, faceShortfall p x) = ∫ _x in p..1, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hp'] at hx
    exact max_eq_right (sub_nonpos.mpr ((one_le_div hp).mpr hx.1))
  have hd : Continuous (fun x : ℝ => x/p) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 p) (hc.intervalIntegrable p 1), hL, hR,
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 p)
        (hd.intervalIntegrable 0 p)]
  simp [intervalIntegral.integral_div, integral_id]
  <;> field_simp [ne_of_gt hp] <;> ring
```
