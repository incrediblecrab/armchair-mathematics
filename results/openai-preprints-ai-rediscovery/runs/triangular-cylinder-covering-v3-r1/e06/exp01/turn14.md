```lean
theorem twoBand_ray_time_span {s t a b p q : ℝ} (hst : s ≤ t)
    (hs : -1 ≤ s) (ht : t ≤ 1)
    (hxs : |a+p*s| ≤ (1+s)/2) (hxt : |a+p*t| ≤ (1+t)/2)
    (hys : |b+q*s| ≤ (1-s)/2) (hyt : |b+q*t| ≤ (1-t)/2) :
    (max (1/2 : ℝ) |p| + max (1/2 : ℝ) |q|)*(t-s) ≤ 2 := by
  have hd := sub_nonneg.mpr hst
  have axis (c v : ℝ) :
      |v|*(t-s) ≤ |c+v*t| + |c+v*s| := by
    calc
      _ = |(c+v*t)-(c+v*s)| := by
        rw [show (c+v*t)-(c+v*s) = v*(t-s) by ring, abs_mul, abs_of_nonneg hd]
      _ ≤ _ := abs_sub _ _
  have hx : max (1/2 : ℝ) |p| * (t-s) ≤ 1+(s+t)/2 := by
    rcases le_total (1/2 : ℝ) |p| with h | h
    · rw [max_eq_right h]
      linarith only [axis a p,hxs,hxt]
    · rw [max_eq_left h]
      linarith only [hs]
  have hy : max (1/2 : ℝ) |q| * (t-s) ≤ 1-(s+t)/2 := by
    rcases le_total (1/2 : ℝ) |q| with h | h
    · rw [max_eq_right h]
      linarith only [axis b q,hys,hyt]
    · rw [max_eq_left h]
      linarith only [ht]
  rw [add_mul]
  linarith only [hx,hy]

theorem twoBand_shifted_aperture {β t : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1)
    (ht : |t| ≤ 1) :
    let W := Real.sqrt (1+2*β^2*t+(2*β^2-1)*t^2)
    (t ≤ 0 → 1+t ≤ W ∧ W ≤ 1+(2*β-1)*t) ∧
    (0 ≤ t → 1+(2*β-1)*t ≤ W ∧ W ≤ 1+t) := by
  intro W
  obtain ⟨hl,hr⟩ := abs_le.mp ht
  have hx : 0 ≤ 1+t := by linarith
  have hy : 0 ≤ 1+(2*β-1)*t := by
    have H := add_nonneg (mul_nonneg hb (show 0 ≤ 1+t by linarith))
      (mul_nonneg (sub_nonneg.mpr hb') (show 0 ≤ 1-t by linarith))
    linarith only [H]
  let Q := 1+2*β^2*t+(2*β^2-1)*t^2
  have e₁ : Q-(1+t)^2 = -2*(1-β)*(1+β)*t*(1+t) := by dsimp [Q]; ring
  have e₂ : Q-(1+(2*β-1)*t)^2 = 2*(1-β)^2*t*(1-t) := by dsimp [Q]; ring
  have bounds (x y : ℝ) (hp : 0 ≤ x) (hq : 0 ≤ y)
      (h₁ : x^2 ≤ Q) (h₂ : Q ≤ y^2) : x ≤ W ∧ W ≤ y := by
    constructor
    · simpa only [Real.sqrt_sq hp] using Real.sqrt_le_sqrt h₁
    · simpa only [Real.sqrt_sq hq] using Real.sqrt_le_sqrt h₂
  have H : 0 ≤ 2*(1-β)*(1+β) := by
    exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hb')) (by linarith)
  have J : 0 ≤ 2*(1-β)^2 := by positivity
  have hminus : 0 ≤ 1-t := by linarith
  constructor
  · intro hn
    apply bounds _ _ hx hy
    · nlinarith only [e₁,mul_nonneg (mul_nonneg H (neg_nonneg.mpr hn)) hx]
    · nlinarith only [e₂,mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos J hn) hminus]
  · intro hp
    apply bounds _ _ hy hx
    · nlinarith only [e₂,mul_nonneg (mul_nonneg J hp) hminus]
    · nlinarith only [e₁,mul_nonneg (mul_nonneg H hp) hx]

#check lintegral_add_right_eq_self
#check lintegral_lintegral_swap
#check lintegral_prod
#check lintegral_indicator
#check ofReal_integral_eq_lintegral_ofReal
#check lintegral_const_mul
#check lintegral_mul_const
```
