```lean
private theorem cut_width_clamped_sum {u A B a b : ℝ}
    (hA : u ≤ A) (hB : u ≤ B) (hab : u ≤ a + b) :
    max 0 u ≤ max 0 (min A a) + max 0 (min B b) := by
  apply max_le
  · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
  · rcases le_total A a with h | h
    · rw [min_eq_left h]
      linarith [le_max_right (0 : ℝ) A, le_max_left (0 : ℝ) (min B b)]
    · rw [min_eq_right h]
      rcases le_total B b with h' | h'
      · rw [min_eq_left h']
        linarith [le_max_left (0 : ℝ) a, le_max_right (0 : ℝ) B]
      · rw [min_eq_right h']
        linarith [le_max_right (0 : ℝ) a, le_max_right (0 : ℝ) b]

-- Normalize a+d=1 for the cut (-a,-b,c,d); put s=d,
-- x=(a-b)/2, y=(d-c)/2. For the positive piece, use slice
-- coordinate r=(1-x)t+xp. Its cut facet and q- facet are parallel
-- within every slice. Reflect and swap x,y for the negative piece.
-- The two RHS terms are the lengths at width level 4*w of the
-- respective lower envelopes after discarding a metric factor >= 1.
theorem cut_aligned_pair_width_layer_bound (s x y w : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) :
    max 0 (1 - 2*w) ≤
      max 0 (min (1 - 2*(1-x)*w) (s - (1-2*x+2*y)*w)) +
      max 0 (min (1 - 2*(1-y)*w) (1-s - (1-2*y+2*x)*w)) := by
  apply cut_width_clamped_sum
  · nlinarith only [mul_nonneg hx hw]
  · nlinarith only [mul_nonneg hy hw]
  · linarith only

theorem cut_aligned_metric_factor (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    Real.sqrt ((1-x)^2 + 3*x^2) ≤ 1 := by
  have h : (1-x)^2 + 3*x^2 ≤ 1 := by
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr hx')]
  simpa using Real.sqrt_le_sqrt h

#check intervalIntegral.integral_mono_on
#check intervalIntegral.integral_const_mul
#check intervalIntegral.integral_sub
```
