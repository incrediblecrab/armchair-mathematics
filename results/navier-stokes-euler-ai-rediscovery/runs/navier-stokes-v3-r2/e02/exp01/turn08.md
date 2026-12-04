```lean
private theorem inverse_square_budget {B t : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t) :
    (∫ r in (0 : ℝ)..t, B / (1 + r) ^ 2) ≤ B := by
  have hd (r : ℝ) (hr : 0 ≤ r) :
      HasDerivAt (fun z : ℝ => -(B / (1 + z))) (B / (1 + r) ^ 2) r := by
    have hden := (hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_id r)
    have h := ((hasDerivAt_const r B).div hden (by change 1 + r ≠ 0; linarith)).neg
    convert h using 1 <;> (try simp [id]) <;> ring
  have hc : ContinuousOn (fun r : ℝ => B / (1 + r) ^ 2) (Icc 0 t) := by
    apply continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
    intro r hr
    exact pow_ne_zero _ (by change 1 + r ≠ 0; linarith [hr.1])
  have hi : IntervalIntegrable (fun r : ℝ => B / (1 + r) ^ 2) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le ht]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => hd r (by rw [uIcc_of_le ht] at hr; exact hr.1)) hi]
  have hnon : 0 ≤ B / (1 + t) := by positivity
  simp only [add_zero, div_one]
  linarith

private theorem sqrt_force_budget {q : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hq : ∀ t ≥ 0, q t ≤ L / (1 + t) ^ 4)
    (hmeas : StronglyMeasurable (fun t : ℝ => q |t|)) :
    ∀ t ≥ 0, IntervalIntegrable (fun r => Real.sqrt (q r)) volume 0 t ∧
      (∫ r in (0 : ℝ)..t, Real.sqrt (q r)) ≤ Real.sqrt L := by
  intro t ht
  let g := fun r : ℝ => Real.sqrt L / (1 + r) ^ 2
  have hg (r : ℝ) (hr : 0 ≤ r) : Real.sqrt (q r) ≤ g r := by
    have h := Real.sqrt_le_sqrt (hq r hr)
    rw [Real.sqrt_div hL] at h
    have he : Real.sqrt ((1 + r) ^ 4) = (1 + r) ^ 2 := by
      rw [show (1 + r) ^ 4 = ((1 + r) ^ 2) ^ 2 by ring,
        Real.sqrt_sq (sq_nonneg _)]
    rwa [he] at h
  have hgc : ContinuousOn g (Icc 0 t) := by
    apply continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
    intro r hr
    exact pow_ne_zero _ (by change 1 + r ≠ 0; linarith [hr.1])
  have hgi : IntervalIntegrable g volume 0 t :=
    (show ContinuousOn g (uIcc 0 t) by rwa [uIcc_of_le ht]).intervalIntegrable
  have hm := ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t))
  have hs : AEStronglyMeasurable (fun r => Real.sqrt (q r)) (volume.restrict (Ioc 0 t)) := by
    apply (Real.continuous_sqrt.comp_stronglyMeasurable hmeas).aestronglyMeasurable.congr
    filter_upwards [hm] with r hr
    simp [Function.comp_def, abs_of_nonneg hr.1.le]
  have hi : IntervalIntegrable (fun r => Real.sqrt (q r)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hgi ⊢
    apply hgi.mono' hs
    filter_upwards [hm] with r hr
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using hg r hr.1.le
  exact ⟨hi, (intervalIntegral.integral_mono_on ht hi hgi
    (fun r hr => hg r hr.1)).trans (inverse_square_budget (Real.sqrt_nonneg L) ht)⟩
```
