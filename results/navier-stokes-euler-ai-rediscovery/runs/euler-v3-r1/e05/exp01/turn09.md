```lean
namespace SwirlPacket

theorem packet_kinematics {H D V V₁ : ℝ → ℝ} {r z Hr Dr V₂ : ℝ}
    (hr : r ≠ 0) (hH : HasDerivAt H Hr r) (hD : HasDerivAt D Dr r)
    (hV : HasDerivAt V (V₁ z) z) (hV₁ : HasDerivAt V₁ V₂ z)
    (hstream : D r = Hr + H r / r) :
    (-H r * V₁ z) + r * deriv (fun s => -H s * V₁ z) r +
        r * deriv (fun s => D r * V s) z = 0 ∧
      deriv (fun s => -H r * V₁ s) z - deriv (fun s => D s * V z) r =
        -H r * V₂ - Dr * V z := by
  have du : HasDerivAt (fun s => -H s * V₁ z) (-Hr * V₁ z) r :=
    hH.neg.mul_const (V₁ z)
  rw [du.deriv, (hV.const_mul (D r)).deriv,
    (hV₁.const_mul (-H r)).deriv, (hD.mul_const (V z)).deriv, hstream]
  constructor
  · field_simp [hr] <;> ring
  · rfl

theorem circulation {H D D₁ V V₁ V₂ : ℝ → ℝ} {a b h : ℝ}
    (cH : ContinuousOn H (uIcc a b)) (cD : ContinuousOn D₁ (uIcc a b))
    (cV : ContinuousOn V (uIcc 0 h)) (cV₂ : ContinuousOn V₂ (uIcc 0 h))
    (hd : ∀ r ∈ uIcc a b, HasDerivAt D (D₁ r) r)
    (hv : ∀ z ∈ uIcc 0 h, HasDerivAt V₁ (V₂ z) z)
    (endD : D b = D a) (bottom : V₁ 0 = 1) (top : V₁ h = 0) :
    (∫ r in a..b, ∫ z in 0..h, -H r * V₂ z - D₁ r * V z) = ∫ r in a..b, H r := by
  have iv : (∫ z in 0..h, V₂ z) = -1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hv cV₂.intervalIntegrable, top, bottom]
    ring
  have id' : (∫ r in a..b, D₁ r) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd cD.intervalIntegrable, endD, sub_self]
  calc
    _ = ∫ r in a..b, H r - D₁ r * (∫ z in 0..h, V z) := by
      apply intervalIntegral.integral_congr
      intro r _
      change (∫ z in 0..h, -H r * V₂ z - D₁ r * V z) =
        H r - D₁ r * (∫ z in 0..h, V z)
      rw [intervalIntegral.integral_sub (f := fun z => -H r * V₂ z)
        (g := fun z => D₁ r * V z) ((continuousOn_const.mul cV₂).intervalIntegrable)
        ((continuousOn_const.mul cV).intervalIntegrable),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, iv]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub (g := fun r => D₁ r * (∫ z in 0..h, V z))
        cH.intervalIntegrable ((cD.mul continuousOn_const).intervalIntegrable),
        intervalIntegral.integral_mul_const, id', zero_mul, sub_zero]

theorem invisible_packet {J H D D₁ V V₁ V₂ : ℝ → ℝ} {a b h : ℝ}
    (cH : ContinuousOn H (uIcc a b)) (cD : ContinuousOn D₁ (uIcc a b))
    (cV : ContinuousOn V (uIcc 0 h)) (cV₂ : ContinuousOn V₂ (uIcc 0 h))
    (hj : ∀ r ∈ uIcc a b, HasDerivAt J (H r) r)
    (hd : ∀ r ∈ uIcc a b, HasDerivAt D (D₁ r) r)
    (hv : ∀ z ∈ uIcc 0 h, HasDerivAt V₁ (V₂ z) z)
    (endJ : J b = J a) (endD : D b = D a) (bottom : V₁ 0 = 1) (top : V₁ h = 0)
    (w : ℝ) :
    (∫ r in a..b, ∫ z in 0..h, w * (-H r * V₂ z - D₁ r * V z)) = 0 := by
  simp_rw [intervalIntegral.integral_const_mul]
  rw [circulation cH cD cV cV₂ hd hv endD bottom top,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hj cH.intervalIntegrable, endJ,
    sub_self, mul_zero]

theorem inverse_square_rate {a : ℝ → ℝ} {t k : ℝ}
    (ha : a t ≠ 0) (da : HasDerivAt a (-k * a t) t) :
    HasDerivAt (fun s => 1 / (a s) ^ 2) (2 * k / (a t) ^ 2) t := by
  have hd : HasDerivAt (fun s => 1 / (a s) ^ 2)
      ((0 * a t ^ 2 - 1 * (2 * a t ^ 1 * (-k * a t))) / (a t ^ 2) ^ 2) t :=
    (hasDerivAt_const t (1 : ℝ)).div (da.pow 2) (pow_ne_zero 2 ha)
  have he : 2 * k / (a t) ^ 2 =
      (0 * a t ^ 2 - 1 * (2 * a t ^ 1 * (-k * a t))) / (a t ^ 2) ^ 2 := by
    field_simp [ha] <;> ring
  rwa [he]

theorem interval_weight_rate {a b : ℝ → ℝ} {t ka kb : ℝ}
    (ha : a t ≠ 0) (hb : b t ≠ 0)
    (da : HasDerivAt a (-ka * a t) t) (db : HasDerivAt b (-kb * b t) t) :
    HasDerivAt (fun s => 1 / (a s) ^ 2 - 1 / (b s) ^ 2)
      (2 * ka / (a t) ^ 2 - 2 * kb / (b t) ^ 2) t :=
  (inverse_square_rate ha da).sub (inverse_square_rate hb db)

end SwirlPacket
```
