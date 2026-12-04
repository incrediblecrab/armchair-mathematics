```lean
namespace VortexTube

#check HasDerivAt.inner
#check HasDerivAt.norm
#check HasDerivAt.norm_sq
#check intervalIntegral.integral_eq_sub_of_hasDerivAt
#check intervalIntegral.integral_add
#check hasDerivAt_integral_of_dominated_loc_of_deriv_le
#check MeasureTheory.integral_integral_swap
#check intervalIntegral.integral_of_le
#check real_inner_comm

abbrev X := EuclideanSpace ℝ (Fin 3)

-- Material label q need not be arclength: ∂q ξ dq = ∂s ξ ds.
theorem line_integration_by_parts
    {w ξ wq ξq : ℝ → X} {a b : ℝ}
    (hw : ∀ q ∈ uIcc a b, HasDerivAt w (wq q) q)
    (hξ : ∀ q ∈ uIcc a b, HasDerivAt ξ (ξq q) q)
    (cw : ContinuousOn wq (uIcc a b))
    (cξ : ContinuousOn ξq (uIcc a b)) :
    (∫ q in a..b, inner ℝ (wq q) (ξ q)) =
      inner ℝ (w b) (ξ b) - inner ℝ (w a) (ξ a) -
        ∫ q in a..b, inner ℝ (w q) (ξq q) := by
  have hwc : ContinuousOn w (uIcc a b) :=
    fun q hq => (hw q hq).continuousAt.continuousWithinAt
  have hξc : ContinuousOn ξ (uIcc a b) :=
    fun q hq => (hξ q hq).continuousAt.continuousWithinAt
  have hs : ContinuousOn (fun q => inner ℝ (wq q) (ξ q)) (uIcc a b) :=
    cw.inner hξc
  have hk : ContinuousOn (fun q => inner ℝ (w q) (ξq q)) (uIcc a b) :=
    hwc.inner cξ
  have hprod (q : ℝ) (hq : q ∈ uIcc a b) :
      HasDerivAt (fun s => inner ℝ (w s) (ξ s))
        (inner ℝ (wq q) (ξ q) + inner ℝ (w q) (ξq q)) q := by
    first
    | exact (hw q hq).inner (hξ q hq)
    | exact (hw q hq).inner ℝ (hξ q hq)
    | simpa only [add_comm] using (hw q hq).inner (hξ q hq)
    | simpa only [add_comm] using (hw q hq).inner ℝ (hξ q hq)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := b) _ hprod (hs.add hk).intervalIntegrable
  rw [intervalIntegral.integral_add hs.intervalIntegrable hk.intervalIntegrable] at he
  linarith only [he]

end VortexTube
```
