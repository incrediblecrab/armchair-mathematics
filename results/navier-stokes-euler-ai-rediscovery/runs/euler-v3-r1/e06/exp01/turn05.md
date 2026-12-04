```lean
namespace VortexTube

abbrev X := EuclideanSpace ℝ (Fin 3)

theorem line_integration_by_parts
    {w ξ wq ξq : ℝ → X} {a b : ℝ}
    (hw : ∀ q ∈ uIcc a b, HasDerivAt w (wq q) q)
    (hξ : ∀ q ∈ uIcc a b, HasDerivAt ξ (ξq q) q)
    (cw : ContinuousOn wq (uIcc a b))
    (cξ : ContinuousOn ξq (uIcc a b)) :
    (∫ q in a..b, Inner.inner ℝ (wq q) (ξ q)) =
      Inner.inner ℝ (w b) (ξ b) - Inner.inner ℝ (w a) (ξ a) -
        ∫ q in a..b, Inner.inner ℝ (w q) (ξq q) := by
  have hwc : ContinuousOn w (uIcc a b) :=
    fun q hq => (hw q hq).continuousAt.continuousWithinAt
  have hξc : ContinuousOn ξ (uIcc a b) :=
    fun q hq => (hξ q hq).continuousAt.continuousWithinAt
  have hs : ContinuousOn (fun q => Inner.inner ℝ (wq q) (ξ q)) (uIcc a b) :=
    cw.inner hξc
  have hk : ContinuousOn (fun q => Inner.inner ℝ (w q) (ξq q)) (uIcc a b) :=
    hwc.inner cξ
  have hprod (q : ℝ) (hq : q ∈ uIcc a b) :
      HasDerivAt (fun s => Inner.inner ℝ (w s) (ξ s))
        (Inner.inner ℝ (wq q) (ξ q) + Inner.inner ℝ (w q) (ξq q)) q := by
    simpa only [add_comm] using HasDerivAt.inner ℝ (hw q hq) (hξ q hq)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := b) hprod (hs.add hk).intervalIntegrable
  rw [intervalIntegral.integral_add hs.intervalIntegrable hk.intervalIntegrable] at he
  linarith only [he]

theorem tangent_norm_rate {Y : ℝ → X} {w : X} {t : ℝ}
    (hY : HasDerivAt Y w t) (hn : 0 < ‖Y t‖) :
    HasDerivAt (fun s => ‖Y s‖) (Inner.inner ℝ (Y t) w / ‖Y t‖) t := by
  have hd := hY.norm_sq.sqrt (pow_ne_zero 2 hn.ne')
  simp only [Real.sqrt_sq, norm_nonneg] at hd
  convert hd using 1
  field_simp [hn.ne'] <;> ring

end VortexTube
```
