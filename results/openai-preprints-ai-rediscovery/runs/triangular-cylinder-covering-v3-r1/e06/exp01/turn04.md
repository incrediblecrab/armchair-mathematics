```lean
theorem twoBand_ball_window {l r t : ℝ}
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hspan : l+r ≤ 4/3)
    (htl : -l ≤ t) (htr : t ≤ r) (ht : |t| ≤ 1) :
    let k := 3*(r-l)/2
    let W := Real.sqrt (1+k*t-2*t^2)
    1-|t| ≤ W ∧ W ≤ 1+|t| := by
  dsimp only
  let k := 3*(r-l)/2
  have hk₁ : -2 ≤ k := by dsimp [k]; linarith
  have hk₂ : k ≤ 2 := by dsimp [k]; linarith
  have ha : 3*r ≤ 2+k := by dsimp [k]; linarith
  have hb : 3*l ≤ 2-k := by dsimp [k]; linarith
  have H : (1-|t|)^2 ≤ 1+k*t-2*t^2 ∧
      1+k*t-2*t^2 ≤ (1+|t|)^2 := by
    rcases le_total 0 t with hp | hn
    · rw [abs_of_nonneg hp]
      constructor
      · nlinarith only [mul_nonneg hp (show 0 ≤ 2+k-3*t by linarith)]
      · nlinarith only [sq_nonneg t, mul_nonneg hp (sub_nonneg.mpr hk₂)]
    · rw [abs_of_nonpos hn]
      constructor
      · nlinarith only [mul_nonneg (neg_nonneg.mpr hn)
            (show 0 ≤ 2-k+3*t by linarith)]
      · nlinarith only [sq_nonneg t, mul_nonneg (neg_nonneg.mpr hn)
            (show 0 ≤ k+2 by linarith)]
  constructor
  · have H' := Real.sqrt_le_sqrt H.1
    rwa [Real.sqrt_sq (sub_nonneg.mpr ht)] at H'
  · have H' := Real.sqrt_le_sqrt H.2
    rwa [Real.sqrt_sq (show 0 ≤ 1+|t| by positivity)] at H'

theorem twoBand_profit_window {t u v W H : ℝ}
    (ht : |t| ≤ 1) (hx : u ≤ 1+t) (hy : v ≤ 1-t)
    (hw : u ≤ W) (hh : v ≤ H) (hp : 0 < u+v-(1+|t|))
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    -(min 1 (H/2)) ≤ t ∧ t ≤ min 1 (W/2) := by
  obtain ⟨hl,hr⟩ := abs_le.mp ht
  have hab₁ := le_abs_self t
  have hab₂ := neg_le_abs t
  constructor
  · rw [neg_le, le_min_iff]
    constructor <;> linarith
  · rw [le_min_iff]
    constructor <;> linarith

theorem twoBand_ball_window_necessary {l r k : ℝ}
    (hl : 0 < l) (hr : 0 < r)
    (hleft : (1-l)^2 ≤ 1+k*(-l)-2*(-l)^2)
    (hright : (1-r)^2 ≤ 1+k*r-2*r^2) : l+r ≤ 4/3 := by
  have ha : 0 ≤ l*(2-k-3*l) := by nlinarith only [hleft]
  have hb : 0 ≤ r*(2+k-3*r) := by nlinarith only [hright]
  have HL := (mul_nonneg_iff_of_pos_left hl).mp ha
  have HR := (mul_nonneg_iff_of_pos_left hr).mp hb
  linarith
```
