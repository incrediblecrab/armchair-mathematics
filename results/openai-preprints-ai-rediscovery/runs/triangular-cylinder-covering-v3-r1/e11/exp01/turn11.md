```lean
theorem sweep_radius_nonneg (A B d e r t : ℝ)
    (hs : A+B=2) (hd : |d| ≤ 1/2+B*r) (he : |e| ≤ 1/2-A*r)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ 1/4+r*(t-A/2) := by
  have h₀ : 0 ≤ 1/4-r*A/2 := by linarith only [he,abs_nonneg e]
  have h₁ : 0 ≤ 1/4+r*B/2 := by linarith only [hd,abs_nonneg d]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht') h₀,mul_nonneg ht h₁,
    mul_eq_zero_of_right (r*t/2) (sub_eq_zero.mpr hs)]

theorem sweep_slice_clipping (A B d e r t : ℝ)
    (hs : A+B=2) (hd : |d| ≤ 1/2+B*r) (he : |e| ≤ 1/2-A*r) :
    let s := t-A/2
    let R := 1/4+r*s
    (t ≤ A/2 → |s*d|+B*R ≤ (1-t)/2 ∧ |s*e|+t/2 ≤ A*R) ∧
    (A/2 ≤ t → |s*d|+(1-t)/2 ≤ B*R ∧ |s*e|+A*R ≤ t/2) := by
  intro s R
  simp only [abs_mul]
  constructor
  · intro ht
    have hn : s ≤ 0 := sub_nonpos.mpr ht
    rw [abs_of_nonpos hn]
    have h₁ := mul_le_mul_of_nonneg_left hd (neg_nonneg.mpr hn)
    have h₂ := mul_le_mul_of_nonneg_left he (neg_nonneg.mpr hn)
    dsimp only [s,R] at *
    constructor <;> linarith only [h₁,h₂,hs]
  · intro ht
    have hp : 0 ≤ s := sub_nonneg.mpr ht
    rw [abs_of_nonneg hp]
    have h₁ := mul_le_mul_of_nonneg_left hd hp
    have h₂ := mul_le_mul_of_nonneg_left he hp
    dsimp only [s,R] at *
    constructor <;> linarith only [h₁,h₂,hs]

theorem sweep_ellipse_coordinate_support (A B k x y R : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hR : 0 ≤ R) (hD : 0 < A^2*B^2-k^2)
    (hF : A^2*x^2+2*k*x*y+B^2*y^2 < (A^2*B^2-k^2)*R^2) :
    |x| < B*R ∧ |y| < A*R := by
  have hx : x^2 < (B*R)^2 := by
    by_contra! h
    nlinarith only [mul_lt_mul_of_pos_left hF (sq_pos_of_pos hB),
      mul_le_mul_of_nonneg_left h hD.le,sq_nonneg (k*x+B^2*y)]
  have hy : y^2 < (A*R)^2 := by
    by_contra! h
    nlinarith only [mul_lt_mul_of_pos_left hF (sq_pos_of_pos hA),
      mul_le_mul_of_nonneg_left h hD.le,sq_nonneg (A^2*x+k*y)]
  constructor
  · simpa only [Real.sqrt_sq_eq_abs,abs_of_nonneg (mul_nonneg hB.le hR)] using
      Real.sqrt_lt_sqrt (sq_nonneg x) hx
  · simpa only [Real.sqrt_sq_eq_abs,abs_of_nonneg (mul_nonneg hA.le hR)] using
      Real.sqrt_lt_sqrt (sq_nonneg y) hy

theorem sweep_slice_mass_integral (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hs : A+B=2) :
    (∫ t : ℝ in 0..1, min (t/A) ((1-t)/B)) = 1/4 := by
  let f := fun t : ℝ => min (t/A) ((1-t)/B)
  have hc : Continuous f := by dsimp only [f]; fun_prop
  have h₀ : 0 ≤ A/2 := by positivity
  have h₁ : A/2 ≤ 1 := by linarith
  have cross (t : ℝ) : t/A ≤ (1-t)/B ↔ t ≤ A/2 := by
    rw [div_le_div_iff₀ hA hB]
    have H := congrArg (fun z : ℝ => t*z) hs
    dsimp only at H
    constructor <;> intro h <;> linarith only [H,h]
  change (∫ t : ℝ in 0..1, f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable volume 0 (A/2)) (hc.intervalIntegrable volume (A/2) 1)]
  have left : (∫ t : ℝ in 0..A/2, f t) = ∫ t : ℝ in 0..A/2, t/A := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le h₀] at ht
    exact min_eq_left ((cross t).mpr ht.2)
  have right : (∫ t : ℝ in A/2..1, f t) = ∫ t : ℝ in A/2..1, (1-t)/B := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le h₁] at ht
    apply min_eq_right
    rw [div_le_div_iff₀ hB hA]
    have H := congrArg (fun z : ℝ => t*z) hs
    dsimp only at H
    linarith only [ht.1,H]
  rw [left,right,intervalIntegral.integral_div,intervalIntegral.integral_div,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (continuous_id.intervalIntegrable _ _),intervalIntegral.integral_const,
    integral_id,integral_id]
  simp only [smul_eq_mul,mul_one]
  rw [show B=2-A by linarith only [hs]]
  field_simp
  <;> ring
```
