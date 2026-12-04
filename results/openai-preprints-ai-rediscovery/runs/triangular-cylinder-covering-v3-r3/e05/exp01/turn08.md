```lean
noncomputable def sheetDomain : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Ioc (0 : ℝ) 1 ∧ z.2 ∈ Icc (z.1-1) (1-z.1)}

lemma sheetDomain_measurable : MeasurableSet sheetDomain := by
  change MeasurableSet
    (((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Ioc 0 1) ∩
      ({z : ℝ × ℝ | z.1-1 ≤ z.2} ∩ {z : ℝ × ℝ | z.2 ≤ 1-z.1}))
  exact (measurable_fst measurableSet_Ioc).inter
    ((measurableSet_le (by fun_prop) measurable_snd).inter
     (measurableSet_le measurable_snd (by fun_prop)))

open scoped Interval in
lemma sheetDomain_volume : volume sheetDomain = 1 := by
  classical
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply sheetDomain_measurable]
  have hsec (t : ℝ) : volume (Prod.mk t ⁻¹' sheetDomain) =
      (Ioc (0:ℝ) 1).indicator (fun y => ENNReal.ofReal (2-2*y)) t := by
    by_cases h : t ∈ Ioc (0:ℝ) 1
    · have hset : Prod.mk t ⁻¹' sheetDomain = Icc (t-1) (1-t) := by
        ext x
        change (t ∈ Ioc (0:ℝ) 1 ∧ x ∈ Icc (t-1) (1-t)) ↔ _
        exact and_iff_right h
      rw [hset,Real.volume_Icc,Set.indicator_of_mem h]
      congr 1
      ring
    · have hset : Prod.mk t ⁻¹' sheetDomain = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact h hx.1
      simp [hset,h]
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Ioc]
  have hlin : IntervalIntegrable (fun t : ℝ => 2-2*t) volume 0 1 :=
    (show Continuous (fun t : ℝ => 2-2*t) by fun_prop).intervalIntegrable _ _
  have hpos : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] (fun t : ℝ => 2-2*t) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc]
      with t ht
    change 0 ≤ 2-2*t
    linarith [ht.2]
  rw [← ofReal_integral_eq_lintegral_ofReal hlin.1 hpos,
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have he : (∫ t : ℝ in 0..1, 2-2*t) = 1 := by
    have hc : IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume 0 1 :=
      continuous_const.intervalIntegrable _ _
    have hm : IntervalIntegrable (fun t : ℝ => 2*t) volume 0 1 :=
      (show Continuous (fun t : ℝ => 2*t) by fun_prop).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hc hm,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_id]
    norm_num
  simp [he]
```
