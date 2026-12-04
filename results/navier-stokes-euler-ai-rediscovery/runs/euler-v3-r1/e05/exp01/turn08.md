```lean
namespace SwirlPacket

-- Streamfunction ψ(r,z) = r H(r) V(z), with D = H' + H/r.
theorem packet_kinematics {H D V V₁ : ℝ → ℝ} {r z Hr Dr V₂ : ℝ}
    (hr : r ≠ 0) (hH : HasDerivAt H Hr r) (hD : HasDerivAt D Dr r)
    (hV : HasDerivAt V (V₁ z) z) (hV₁ : HasDerivAt V₁ V₂ z)
    (hstream : D r = Hr + H r / r) :
    (-H r * V₁ z) + r * deriv (fun s => -H s * V₁ z) r +
        r * deriv (fun s => D r * V s) z = 0 ∧
      deriv (fun s => -H r * V₁ s) z - deriv (fun s => D s * V z) r =
        -H r * V₂ - Dr * V z := by
  rw [(hH.neg.mul_const (V₁ z)).deriv, (hV.const_mul (D r)).deriv,
    (hV₁.const_mul (-H r)).deriv, (hD.mul_const (V z)).deriv, hstream]
  constructor
  · field_simp [hr]
    <;> ring
  · rfl

-- Integral of r q for the packet, before multiplication by the constant label weight.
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
      rw [intervalIntegral.integral_sub
        ((continuousOn_const.mul cV₂).intervalIntegrable)
        ((continuousOn_const.mul cV).intervalIntegrable),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, iv]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub cH.intervalIntegrable
        ((cD.mul continuousOn_const).intervalIntegrable),
        intervalIntegral.integral_mul_const, id', zero_mul, sub_zero]

-- Choosing H = J' lets the moment vanish even though H is nonzero on the equator.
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

end SwirlPacket
```
