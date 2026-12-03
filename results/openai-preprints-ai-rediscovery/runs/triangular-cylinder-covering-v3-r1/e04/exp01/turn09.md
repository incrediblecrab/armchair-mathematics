```lean
private theorem edgeMoment_chord_three {f : ℝ → ℝ} {L x y z : ℝ}
    (hf : ConcaveOn ℝ (Icc 0 L) f) (hx : x ∈ Icc 0 L) (hz : z ∈ Icc 0 L)
    (hxy : x ≤ y) (hyz : y ≤ z) (hxz : x < z) :
    (z-y)*f x + (y-x)*f z ≤ (z-x)*f y := by
  have hd := sub_pos.mpr hxz
  let a := (z-y)/(z-x)
  let b := (y-x)/(z-x)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hyz) hd.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hxy) hd.le
  have hab : a+b=1 := by dsimp [a,b]; field_simp [hd.ne']; ring
  have hid : a*x+b*z=y := by dsimp [a,b]; field_simp [hd.ne']; ring
  have h := hf.2 hx hz ha hb hab
  simp only [smul_eq_mul, hid] at h
  calc
    _ = (z-x)*(a*f x+b*f z) := by dsimp [a,b]; field_simp [hd.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h hd.le

theorem edgeMoment_secant_kernel {f : ℝ → ℝ} {L p q t : ℝ}
    (hf : ConcaveOn ℝ (Icc 0 L) f) (hp : p ∈ Icc 0 L) (hq : q ∈ Icc 0 L)
    (ht : t ∈ Icc 0 L) (hpq : p < q) :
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

-- H = E[(s²+8x²-1/2)y²], J = E[(s²+8x²-1/2)(s²+2x²)/4].
-- Concavity of E[y²|s,x] + γ(s²+2x²)/4 would require H+γJ ≤ 0.
theorem edgeMoment_curvature_cap (H J γ : ℝ)
    (hcycle : H + 1/360 + (1/8)/2 = 1/15)
    (htriangle : 4*J = 1/15 + 10/360 + 16/240 - (1/6 + 2/24)/2)
    (htest : H + γ*J ≤ 0) : γ ≤ -(2/13) := by
  have hH : H = 1/720 := by linarith only [hcycle]
  have hJ : J = 13/1440 := by linarith only [htriangle]
  rw [hH,hJ] at htest
  linarith only [htest]
```
