```lean
namespace AxialAnnulus

theorem signed_work_identity {H S B w q : ℝ → ℝ} {a b : ℝ}
    (dB : ∀ t ∈ uIcc a b, HasDerivAt B (H t + S t) t)
    (dw : ∀ t ∈ uIcc a b, HasDerivAt w (q t) t)
    (cH : ContinuousOn H (uIcc a b)) (cS : ContinuousOn S (uIcc a b))
    (cq : ContinuousOn q (uIcc a b)) :
    (∫ t in a..b, w t * S t) =
      w b * B b - w a * B a - (∫ t in a..b, q t * B t) -
        ∫ t in a..b, w t * H t := by
  have cB : ContinuousOn B (uIcc a b) :=
    fun t ht => (dB t ht).continuousAt.continuousWithinAt
  have cw : ContinuousOn w (uIcc a b) :=
    fun t ht => (dw t ht).continuousAt.continuousWithinAt
  have hd (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun s => w s * B s)
        ((q t * B t + w t * H t) + w t * S t) t := by
    convert (dw t ht).mul (dB t ht) using 1 <;> first | rfl | ring
  have i₁ := (cq.mul cB).intervalIntegrable
  have i₂ := (cw.mul cH).intervalIntegrable
  have i₃ := (cw.mul cS).intervalIntegrable
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((i₁.add i₂).add i₃)
  rw [intervalIntegral.integral_add (i₁.add i₂) i₃,
      intervalIntegral.integral_add i₁ i₂] at he
  linarith only [he]

theorem signed_work_lower {H S B w q : ℝ → ℝ} {a b L U : ℝ} (hab : a ≤ b)
    (dB : ∀ t ∈ uIcc a b, HasDerivAt B (H t + S t) t)
    (dw : ∀ t ∈ uIcc a b, HasDerivAt w (q t) t)
    (cH : ContinuousOn H (uIcc a b)) (cS : ContinuousOn S (uIcc a b))
    (cq : ContinuousOn q (uIcc a b))
    (hB : ∀ t ∈ Icc a b, L ≤ B t ∧ B t ≤ U) :
    -(∫ t in a..b, w t * H t) + w b * (B b - U) + w a * (U - B a) -
        (U - L) * (∫ t in a..b, max (-(q t)) 0) ≤
      ∫ t in a..b, w t * S t := by
  have db (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun s => B s - U) (H t + S t) t := (dB t ht).sub_const U
  have cb : ContinuousOn (fun s => B s - U) (uIcc a b) :=
    fun t ht => (db t ht).continuousAt.continuousWithinAt
  have cm : ContinuousOn (fun t => max (-(q t)) 0) (uIcc a b) :=
    cq.neg.max continuousOn_const
  have hi : (∫ t in a..b, q t * (B t - U)) ≤
      ∫ t in a..b, (U - L) * max (-(q t)) 0 := by
    apply intervalIntegral.integral_mono_on hab (cq.mul cb).intervalIntegrable
      (continuousOn_const.mul cm).intervalIntegrable
    intro t ht
    calc
      q t * (B t - U) = (-(q t)) * (U - B t) := by ring
      _ ≤ max (-(q t)) 0 * (U - B t) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr (hB t ht).2)
      _ ≤ max (-(q t)) 0 * (U - L) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left (hB t ht).1 U) (le_max_right _ _)
      _ = _ := mul_comm _ _
  rw [intervalIntegral.integral_const_mul] at hi
  rw [signed_work_identity db dw cH cS cq]
  linarith only [hi]

end AxialAnnulus
```
