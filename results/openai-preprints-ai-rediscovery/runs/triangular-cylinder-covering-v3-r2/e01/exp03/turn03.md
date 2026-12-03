```lean
theorem fiberProfile_massCap {H : ℝ → ℝ} {r : ℝ}
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (hcross : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ 1 →
      H x * (1 - y) ≤ H y * (1 - x))
    (hL : IntervalIntegrable (fun x => x * H x) volume 0 r)
    (hU : IntervalIntegrable (fun x => x * H x) volume r 1) :
    (∫ x in 0..r, x * H x) ≤
      (3 * r ^ 2 - 2 * r ^ 3) * ∫ x in (0 : ℝ)..1, x * H x := by
  by_cases he : r = 1
  · norm_num [he]
  have hd : 0 < 1 - r := sub_pos.mpr (lt_of_le_of_ne hr₁ he)
  let G : ℝ → ℝ := fun x => x ^ 1 - x ^ 2
  let p : ℝ → ℝ := fun x => 3 * x ^ 2 - 2 * x ^ 3
  have hG : Continuous G := by dsimp [G]; fun_prop
  have hGint (a b : ℝ) : (∫ x in a..b, G x) = (p b - p a) / 6 := by
    have h₁ : Continuous (fun x : ℝ => x ^ 1) := by fun_prop
    have h₂ : Continuous (fun x : ℝ => x ^ 2) := by fun_prop
    dsimp only [G, p]
    rw [intervalIntegral.integral_sub h₁.continuousOn.intervalIntegrable
      h₂.continuousOn.intervalIntegrable, integral_pow, integral_pow]
    ring
  have hlow := intervalIntegral.integral_mono_on hr₀ (hL.const_mul (1 - r))
    (show IntervalIntegrable (fun x => H r * G x) volume 0 r from
      (continuous_const.mul hG).continuousOn.intervalIntegrable)
    (by
      intro x hx
      change (1 - r) * (x * H x) ≤ H r * (x ^ 1 - x ^ 2)
      nlinarith only [mul_le_mul_of_nonneg_left (hcross hx.1 hx.2 hr₁) hx.1])
  have hupp := intervalIntegral.integral_mono_on hr₁
    (show IntervalIntegrable (fun x => H r * G x) volume r 1 from
      (continuous_const.mul hG).continuousOn.intervalIntegrable)
    (hU.const_mul (1 - r))
    (by
      intro x hx
      change H r * (x ^ 1 - x ^ 2) ≤ (1 - r) * (x * H x)
      nlinarith only [mul_le_mul_of_nonneg_left (hcross hr₀ hx.1 hx.2) (hr₀.trans hx.1)])
  have h0 : p 0 = 0 := by norm_num [p]
  have h1 : p 1 = 1 := by norm_num [p]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hGint,
    h0, sub_zero] at hlow
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hGint,
    h1] at hupp
  have hp : 0 ≤ p r := by
    dsimp [p]
    nlinarith only [mul_nonneg (sq_nonneg r) (show 0 ≤ 3 - 2 * r by linarith)]
  have hq : 0 ≤ 1 - p r := by
    dsimp [p]
    nlinarith only [mul_nonneg (sq_nonneg (1 - r)) (show 0 ≤ 1 + 2 * r by linarith)]
  change _ ≤ p r * _
  rw [← intervalIntegral.integral_add_adjacent_intervals hL hU]
  apply (mul_le_mul_iff_of_pos_left hd).mp
  nlinarith only [mul_le_mul_of_nonneg_right hlow hq, mul_le_mul_of_nonneg_right hupp hp]
```
