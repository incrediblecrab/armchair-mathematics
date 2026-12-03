```lean
theorem li_quadratic_bound_of_two_point_tests (L : ℕ → ℝ) (h0 : L 0 = 0)
    (h : ∀ (n : ℕ) (u v : ℝ), 0 ≤
      2 * L 1 * (u ^ 2 + v ^ 2) +
      2 * (L (n + 2) - 2 * L (n + 1) + L n) * u * v) :
    ∀ n : ℕ, |L n| ≤ (n : ℝ) ^ 2 * L 1 := by
  have hp : 0 ≤ L 1 := by linarith [h 0 1 0]
  have hb (n : ℕ) : |L (n + 2) - 2 * L (n + 1) + L n| ≤ 2 * L 1 := by
    exact abs_le.mpr ⟨by linarith [h n 1 1], by linarith [h n 1 (-1)]⟩
  have hd (n : ℕ) : |L (n + 1) - L n| ≤ (2 * (n : ℝ) + 1) * L 1 := by
    induction n with
    | zero => simp [h0, abs_of_nonneg hp]
    | succ n ih =>
      calc
        _ = |(L (n + 2) - 2 * L (n + 1) + L n) + (L (n + 1) - L n)| := by
          congr 1 <;> ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ 2 * L 1 + (2 * (n : ℝ) + 1) * L 1 := add_le_add (hb n) ih
        _ = _ := by push_cast; ring
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    calc
      _ = |(L (n + 1) - L n) + L n| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
      _ ≤ (2 * (n : ℝ) + 1) * L 1 + (n : ℝ) ^ 2 * L 1 := add_le_add (hd n) ih
      _ = _ := by push_cast; ring

theorem li_summable_of_quadratic_bound (L : ℕ → ℝ)
    (h : ∀ n : ℕ, |L n| ≤ (n : ℝ) ^ 2 * L 1)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => |L n| * r ^ n) := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one 2 (r := r)
    (by rwa [Real.norm_eq_abs, abs_of_nonneg hr])
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hr n))
    (fun n => ?_) (hs.mul_left (L 1))
  calc
    _ ≤ ((n : ℝ) ^ 2 * L 1) * r ^ n := mul_le_mul_of_nonneg_right (h n) (pow_nonneg hr n)
    _ = _ := by ring

#check FormalMultilinearSeries.ofScalars
#check FormalMultilinearSeries.le_radius_of_summable_norm
#check FormalMultilinearSeries.hasFPowerSeriesOnBall
#check FormalMultilinearSeries.sum
#check Metric.eball
#check completedRiemannZeta₀
#check completedRiemannZeta_eq
#check differentiable_completedRiemannZeta₀
```
