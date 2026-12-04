```lean
noncomputable def sheetDomain : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc (z.1-1) (1-z.1)}

lemma sheetDomain_measurable : MeasurableSet sheetDomain := by
  change MeasurableSet
    (((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Icc 0 1) ∩
      ({z : ℝ × ℝ | z.1-1 ≤ z.2} ∩ {z : ℝ × ℝ | z.2 ≤ 1-z.1}))
  exact (measurable_fst measurableSet_Icc).inter
    ((measurableSet_le (by fun_prop) measurable_snd).inter
     (measurableSet_le measurable_snd (by fun_prop)))

open scoped Interval in
lemma sheetDomain_volume : volume sheetDomain = 1 := by
  classical
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply sheetDomain_measurable]
  have hsec (t : ℝ) : volume (Prod.mk t ⁻¹' sheetDomain) =
      (Icc (0:ℝ) 1).indicator (fun y => ENNReal.ofReal (2-2*y)) t := by
    by_cases h : t ∈ Icc (0:ℝ) 1
    · have hset : Prod.mk t ⁻¹' sheetDomain = Icc (t-1) (1-t) := by
        ext x
        simp [sheetDomain,h]
      rw [hset,Real.volume_Icc,Set.indicator_of_mem h]
      congr 1
      ring
    · have hset : Prod.mk t ⁻¹' sheetDomain = ∅ := by
        ext x
        simp [sheetDomain,h]
      simp [hset,h]
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Icc, ← Measure.restrict_Ioc_eq_restrict_Icc]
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
    rw [intervalIntegral.integral_sub continuous_const.intervalIntegrable
      (show Continuous (fun t : ℝ => 2*t) by fun_prop).intervalIntegrable,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_id]
    norm_num
  simp [he]
```
