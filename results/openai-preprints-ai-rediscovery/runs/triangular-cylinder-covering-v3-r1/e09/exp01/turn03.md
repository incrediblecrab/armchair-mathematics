```lean
private theorem triSep_pair_flux (x y f g c a b : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (hbal : f + c*y = g + c*x) :
    (x*f+y*g)*(|a|+|b|) ≤
      (x+y)*(f*|a|+g*|b|+c*|y*a+x*b|) := by
  have ha : |y*a| ≤ |y*a+x*b| + |x*b| := by
    simpa only [add_neg_cancel_right, abs_neg] using abs_add_le (y*a+x*b) (-(x*b))
  have hb : |x*b| ≤ |y*a+x*b| + |y*a| := by
    simpa only [add_comm (y*a) (x*b), add_neg_cancel_right, abs_neg] using
      abs_add_le (y*a+x*b) (-(y*a))
  rw [abs_mul, abs_of_nonneg hy, abs_mul, abs_of_nonneg hx] at ha
  rw [abs_mul, abs_of_nonneg hx, abs_mul, abs_of_nonneg hy] at hb
  have h₁ : 0 ≤ |y*a+x*b| + (y*|a|-x*|b|) := by linarith only [hb]
  have h₂ : 0 ≤ |y*a+x*b| - (y*|a|-x*|b|) := by linarith only [ha]
  have hf : f = g + c*(x-y) := by linarith only [hbal]
  rw [hf]
  nlinarith only [mul_nonneg hc
    (add_nonneg (mul_nonneg hx h₁) (mul_nonneg hy h₂))]

theorem triSep_tetra_cap_pair (x y other f g c a b : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hs : x+y ≤ 2) (hc : 0 ≤ c)
    (hf : 1-2*y+y^2-other ≤ f) (hg : 1-2*x+x^2-other ≤ g)
    (hbal : f+c*y = g+c*x) :
    (1/2-x*y-other)*(|a|+|b|) ≤ f*|a|+g*|b|+c*|y*a+x*b| := by
  have hxy : 0 < x+y := add_pos hx hy
  have hmean : (1/2-x*y-other)*(x+y) ≤ x*f+y*g := by
    nlinarith only [mul_le_mul_of_nonneg_left hf hx.le, mul_le_mul_of_nonneg_left hg hy.le,
      mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (x-y)),
      mul_nonneg hxy.le (sq_nonneg (1-x-y))]
  have h := triSep_pair_flux x y f g c a b hx.le hy.le hc hbal
  have hm := mul_le_mul_of_nonneg_right hmean (add_nonneg (abs_nonneg a) (abs_nonneg b))
  by_contra! hn
  have ht := mul_lt_mul_of_pos_left hn hxy
  nlinarith only [h,hm,ht]
```
