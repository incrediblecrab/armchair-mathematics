```lean
theorem corner_ball_fiber_fit (s c x y : ℝ)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hc : 1/4 ≤ c) (hc' : c ≤ 3/4)
    (hball : (s-c)^2 + x^2 + y^2 ≤ (1/2-c)^2 + 1/8) :
    (s ≤ 1/2 → y^2 ≤ (1-s)^2/2) ∧ (1/2 ≤ s → x^2 ≤ s^2/2) := by
  constructor
  · intro h
    have H := mul_nonneg (show 0 ≤ 1/2-s by linarith)
      (show 0 ≤ 2*c+1/4-3*s/2 by linarith)
    nlinarith only [H,hball,sq_nonneg x]
  · intro h
    have H := mul_nonneg (show 0 ≤ s-1/2 by linarith)
      (show 0 ≤ 3*s/2+3/4-2*c by linarith)
    nlinarith only [H,hball,sq_nonneg y]

theorem corner_ball_two_hole_test (d e x y : ℝ)
    (hd : 0 < d) (hd' : d ≤ 1/2) (he : 0 < e) (he' : e ≤ 1/2)
    (hx : x^2 ≤ (1/2-d)^2/2) (hy : y^2 ≤ (1/2-e)^2/2) :
    (∃ h : ℝ, -(1/8) ≤ h ∧ h ≤ 1/8 ∧
        (d+h)^2+x^2 ≤ h^2+1/8 ∧ (e-h)^2+y^2 ≤ h^2+1/8) ↔
      e*(d^2+x^2-1/8) + d*(e^2+y^2-1/8) ≤ 0 := by
  constructor
  · rintro ⟨h,_,_,hl,hr⟩
    nlinarith only [mul_le_mul_of_nonneg_left hl he.le,
      mul_le_mul_of_nonneg_left hr hd.le]
  · intro h
    let l := (e^2+y^2-1/8)/(2*e)
    let u := (1/8-d^2-x^2)/(2*d)
    have hl : l*(2*e) = e^2+y^2-1/8 := div_mul_cancel₀ _ (by positivity)
    have hu : u*(2*d) = 1/8-d^2-x^2 := div_mul_cancel₀ _ (by positivity)
    have hlu : l ≤ u := by
      apply (div_le_div_iff₀ (by positivity : 0 < 2*e) (by positivity : 0 < 2*d)).2
      linarith
    have hli : l ≤ 1/8 := by
      apply (div_le_iff₀ (by positivity : 0 < 2*e)).2
      nlinarith only [hy,mul_nonneg he.le (sub_nonneg.mpr he')]
    have hui : -(1/8) ≤ u := by
      apply (le_div_iff₀ (by positivity : 0 < 2*d)).2
      nlinarith only [hx,mul_nonneg hd.le (sub_nonneg.mpr hd')]
    let t := max (-(1/8) : ℝ) l
    have ht : t ≤ u := max_le hui hlu
    refine ⟨t, le_max_left _ _, max_le (by norm_num) hli, ?_, ?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ 2*d by positivity),hu]
    · nlinarith only [mul_le_mul_of_nonneg_right (show l ≤ t from le_max_right _ _)
        (show 0 ≤ 2*e by positivity),hl]
```
