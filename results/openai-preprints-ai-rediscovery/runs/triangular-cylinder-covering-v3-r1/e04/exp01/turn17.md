```lean
private theorem edgeMoment_chord_three {f : ℝ → ℝ} {x y z : ℝ}
    (hf : ConcaveOn ℝ (Icc 0 1) f) (hx : x ∈ Icc 0 1) (hz : z ∈ Icc 0 1)
    (hxy : x ≤ y) (hyz : y ≤ z) (hxz : x < z) :
    (z-y)*f x + (y-x)*f z ≤ (z-x)*f y := by
  have hd := sub_pos.mpr hxz
  let a := (z-y)/(z-x)
  let b := (y-x)/(z-x)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hyz) hd.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hxy) hd.le
  have hab : a+b=1 := by dsimp [a,b]; field_simp [hd.ne'] <;> ring
  have hid : a*x+b*z=y := by dsimp [a,b]; field_simp [hd.ne'] <;> ring
  have h := hf.2 hx hz ha hb hab
  simp only [smul_eq_mul, hid] at h
  calc
    _ = (z-x)*(a*f x+b*f z) := by dsimp [a,b]; field_simp [hd.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h hd.le

private theorem edgeMoment_secant_kernel {f : ℝ → ℝ} {p q t : ℝ}
    (hf : ConcaveOn ℝ (Icc 0 1) f) (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1)
    (ht : t ∈ Icc 0 1) (hpq : p < q) :
    ((t-p)*(t-q))*((q-p)*f t - ((q-t)*f p + (t-p)*f q)) ≤ 0 := by
  rcases le_total t p with h | h
  · have H := edgeMoment_chord_three hf ht hq h hpq.le (h.trans_lt hpq)
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (h.trans hpq.le))) (by linarith only [H])
  · rcases le_total t q with k | k
    · have H := edgeMoment_chord_three hf hp hq h k hpq
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr k))
        (sub_nonneg.mpr H)
    · have H := edgeMoment_chord_three hf hp ht hpq.le k (hpq.trans_le k)
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)) (by linarith only [H])

private theorem edgeMoment_affine_zero (A B : ℝ) :
    (∫ t : ℝ in 0..1, (6*t^2-6*t+1)*(A*t+B)) = 0 := by
  calc
    _ = ∫ t : ℝ in 0..1, (6*A)*t^3 + (6*B-6*A)*t^2 + (A-6*B)*t^1 + B := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      ring
    _ = _ := by
      simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
        [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
         integral_pow, intervalIntegral.integral_const, smul_eq_mul]
      norm_num <;> ring

-- No assumption of twice differentiability of the conditional moment is needed.
theorem edgeMoment_concave_chord_integral {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Icc 0 1) f)
    (hint : IntervalIntegrable (fun t : ℝ => (6*t^2-6*t+1)*f t) volume 0 1) :
    (∫ t : ℝ in 0..1, (6*t^2-6*t+1)*f t) ≤ 0 := by
  let p := (3-Real.sqrt 3)/6
  let q := (3+Real.sqrt 3)/6
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hs' : 0 < Real.sqrt 3 := by positivity
  have hs'' : Real.sqrt 3 ≤ 3 := by nlinarith
  have hp : p ∈ Icc 0 1 := by constructor <;> dsimp [p] <;> linarith
  have hq : q ∈ Icc 0 1 := by constructor <;> dsimp [q] <;> linarith
  have hpq : p < q := by dsimp [p,q]; linarith
  let A := f q - f p
  let B := q*f p - p*f q
  have hpt (t : ℝ) (ht : t ∈ Icc 0 1) :
      (q-p)*((6*t^2-6*t+1)*f t) ≤ (6*t^2-6*t+1)*(A*t+B) := by
    have H := edgeMoment_secant_kernel hf hp hq ht hpq
    have hk : 6*t^2-6*t+1 = 6*(t-p)*(t-q) := by
      dsimp [p,q]
      linear_combination hs/6
    rw [hk]
    dsimp [A,B]
    nlinarith only [H]
  have h := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
    (hint.const_mul (q-p))
    (show IntervalIntegrable (fun t : ℝ => (6*t^2-6*t+1)*(A*t+B)) volume 0 1
      from (by fun_prop : Continuous _).intervalIntegrable _ _)
    hpt
  change (∫ t : ℝ in 0..1, (q-p)*((6*t^2-6*t+1)*f t)) ≤ _ at h
  rw [intervalIntegral.integral_const_mul, edgeMoment_affine_zero] at h
  by_contra! hbad
  exact (not_lt_of_ge h) (mul_pos (sub_pos.mpr hpq) hbad)
```
