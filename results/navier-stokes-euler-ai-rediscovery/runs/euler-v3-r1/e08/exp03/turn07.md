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
  have i₁ : IntervalIntegrable (fun t => q t * B t) volume a b :=
    (cq.mul cB).intervalIntegrable
  have i₂ : IntervalIntegrable (fun t => w t * H t) volume a b :=
    (cw.mul cH).intervalIntegrable
  have i₃ : IntervalIntegrable (fun t => w t * S t) volume a b :=
    (cw.mul cS).intervalIntegrable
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
  have cm : ContinuousOn (fun t => max (-(q t)) 0) (uIcc a b) := by
    have e : (fun t => max (-(q t)) 0) = (fun t => (|q t| - q t) * (1 / 2)) := by
      funext t
      rcases le_total (q t) 0 with h | h
      · rw [max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]
        ring
      · rw [max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
        ring
    rw [e]
    exact (cq.abs.sub cq).mul continuousOn_const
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

theorem affine_doubling_signed_budget {J a g H B S : ℝ → ℝ} {s t : ℝ}
    (hst : s < t) (hJ : ∀ u ∈ uIcc s t, 0 < J u)
    (dJ : ∀ u ∈ uIcc s t, HasDerivAt J (a u * J u) u)
    (da : ∀ u ∈ uIcc s t, HasDerivAt a (-(H u) - a u ^ 2) u)
    (dB : ∀ u ∈ uIcc s t, HasDerivAt B
      (H u - ((-61 / 70 : ℝ) * a u ^ 2 + (2 / 5 : ℝ) * g u ^ 2) + S u) u)
    (cS : ContinuousOn S (uIcc s t)) (cg : ContinuousOn g (uIcc s t))
    (doubling : J t = 2 * J s) :
    (B t + a t) - (B s + a s) +
        (9 / 70 : ℝ) * ((Real.log 2) ^ 2 / (t - s)) +
        (2 / 5 : ℝ) * (∫ u in s..t, g u ^ 2) ≤ ∫ u in s..t, S u := by
  have ca : ContinuousOn a (uIcc s t) :=
    fun u hu => (da u hu).continuousAt.continuousWithinAt
  have dsum (u : ℝ) (hu : u ∈ uIcc s t) :
      HasDerivAt (fun x => B x + a x)
        ((S u - (9 / 70 : ℝ) * a u ^ 2) - (2 / 5 : ℝ) * g u ^ 2) u := by
    convert (dB u hu).add (da u hu) using 1 <;> first | rfl | ring
  have ia : IntervalIntegrable (fun u => (9 / 70 : ℝ) * a u ^ 2) volume s t :=
    (continuousOn_const.mul (ca.pow 2)).intervalIntegrable
  have ig : IntervalIntegrable (fun u => (2 / 5 : ℝ) * g u ^ 2) volume s t :=
    (continuousOn_const.mul (cg.pow 2)).intervalIntegrable
  have iS : IntervalIntegrable S volume s t := cS.intervalIntegrable
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt dsum ((iS.sub ia).sub ig)
  rw [intervalIntegral.integral_sub (iS.sub ia) ig,
      intervalIntegral.integral_sub iS ia] at he
  simp only [intervalIntegral.integral_const_mul] at he
  have dlog (u : ℝ) (hu : u ∈ uIcc s t) :
      HasDerivAt (fun x => Real.log (J x)) (a u) u := by
    convert (dJ u hu).log (hJ u hu).ne' using 1 <;> field_simp [(hJ u hu).ne']
  have hl := intervalIntegral.integral_eq_sub_of_hasDerivAt dlog ca.intervalIntegrable
  change (∫ u in s..t, a u) = Real.log (J t) - Real.log (J s) at hl
  rw [doubling, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (hJ s left_mem_uIcc).ne'] at hl
  have hint : (∫ u in s..t, a u) = Real.log 2 := by linarith only [hl]
  have hc := VortexTube.projected_time_action hst ca
  rw [hint] at hc
  have hcs : (Real.log 2) ^ 2 / (t - s) ≤ ∫ u in s..t, a u ^ 2 :=
    (div_le_iff₀ (sub_pos.mpr hst)).mpr (by simpa only [mul_comm] using hc)
  linarith only [he, hcs]

end AxialAnnulus
```
