```lean
theorem corner_min_bridge_admissible (x y a b z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : 0 ≤ z) (hz' : z ≤ min (1-x-y) (1-a-b)) :
    let w := min (1-x-y) (1-a-b) - z
    0 ≤ w ∧
    (x+y+z ≤ 1 ∧ x+y+w ≤ 1 ∧ x+z+w ≤ 1 ∧ y+z+w ≤ 1) ∧
    (a+b+z ≤ 1 ∧ a+b+w ≤ 1 ∧ a+z+w ≤ 1 ∧ b+z+w ≤ 1) := by
  have h₁ := min_le_left (1-x-y) (1-a-b)
  have h₂ := min_le_right (1-x-y) (1-a-b)
  dsimp only
  constructor
  · linarith
  constructor <;> repeat' apply And.intro
  all_goals linarith

private theorem corner_bridge_quadrature (a b c d : ℝ) :
    (∫ t : ℝ in a..b, c*t^1+d*t^2) =
      c*(b^2-a^2)/2 + d*(b^3-a^3)/3 := by
  simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow]
  norm_num <;> ring

private theorem corner_bridge_tail (a : ℝ) :
    (∫ t : ℝ in a..1, t*(1-t)) = 1/6-a^2/2+a^3/3 := by
  calc
    _ = ∫ t : ℝ in a..1, 1*t^1+(-1)*t^2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      ring
    _ = _ := by rw [corner_bridge_quadrature]; ring

theorem corner_min_bridge_fixed_pair_price (q z : ℝ)
    (hz : 0 ≤ z) (hzq : z ≤ q) (hq : q ≤ 1) :
    6*((∫ t : ℝ in z..q, q*(1-t)) + (∫ t : ℝ in q..1, t*(1-t))) ≤ 3 := by
  have he : (∫ t : ℝ in z..q, q*(1-t)) = q*(q-z)-q*(q^2-z^2)/2 := by
    calc
      _ = ∫ t : ℝ in z..q, q-q*t^1 := by
        apply intervalIntegral.integral_congr
        intro t ht
        ring
      _ = _ := by
        rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
          (by apply Continuous.intervalIntegrable; fun_prop)]
        simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
          integral_pow, smul_eq_mul]
        norm_num <;> ring
  rw [he, corner_bridge_tail]
  have h₁ : 0 ≤ (1-q)*(2+2*q-q^2) := by
    apply mul_nonneg (by linarith)
    nlinarith only [mul_nonneg (hz.trans hzq) (sub_nonneg.mpr hq), hz.trans hzq]
  have h₂ : 0 ≤ q*z*(2-z) := mul_nonneg (mul_nonneg (hz.trans hzq) hz) (by linarith)
  nlinarith only [h₁,h₂]

theorem corner_min_bridge_aux_pair_price (x s : ℝ)
    (hx : 0 ≤ x) (hs : 0 ≤ s) (hxs : x+s ≤ 1) :
    6*((∫ t : ℝ in s..1, t*(1-t)) + (1-s)*(∫ t : ℝ in s..(1-x), t^1)) ≤ 4 := by
  rw [corner_bridge_tail, integral_pow]
  norm_num
  have h₁ : 0 ≤ s^2*(3-2*s) := mul_nonneg (sq_nonneg _) (by linarith)
  have h₂ : (1-x)^2 ≤ 1 := by nlinarith only [mul_nonneg hx (show 0 ≤ 2-x by linarith)]
  have h₃ : (1-s)*((1-x)^2-s^2) ≤ 1 := by
    calc
      _ ≤ (1-s)*1 := mul_le_mul_of_nonneg_left (by nlinarith only [h₂,sq_nonneg s]) (by linarith)
      _ ≤ 1 := by linarith
  nlinarith only [h₁,h₃]
```
