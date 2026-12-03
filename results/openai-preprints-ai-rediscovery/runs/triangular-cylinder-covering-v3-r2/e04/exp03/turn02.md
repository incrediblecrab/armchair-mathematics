```lean
open MeasureTheory Set
open scoped ENNReal

theorem trace_penalty_bound (a : ℝ) (ha : 0 ≤ a)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hcap : ν ≤ volume)
    (hm : ν.real univ = 2*a) (h2 : Integrable (fun x : ℝ => x^2) ν) :
    2*a^3/3 + (∫ x, max (x^2-a^2) 0 ∂ν) ≤ ∫ x, x^2 ∂ν := by
  let I := Icc (-a) a
  let d : ℝ → ℝ := I.indicator (fun x => a^2-x^2)
  have hI : MeasurableSet I := measurableSet_Icc
  have hdint : Integrable d volume := by
    apply (integrable_indicator_iff hI).mpr
    exact (by fun_prop : Continuous (fun x : ℝ => a^2-x^2)).continuousOn.integrableOn_compact
      isCompact_Icc
  have hd : ∀ x, d x = max (a^2-x^2) 0 := by
    intro x
    by_cases h : x ∈ I
    · have h' : -a ≤ x ∧ x ≤ a := h
      rw [show d x = a^2-x^2 from indicator_of_mem h _, max_eq_left]
      nlinarith [mul_nonneg (show 0 ≤ a+x by linarith) (show 0 ≤ a-x by linarith)]
    · rw [show d x = 0 from indicator_of_notMem h _, max_eq_right]
      change ¬ (-a ≤ x ∧ x ≤ a) at h
      rcases lt_or_ge x (-a) with h₁ | h₁
      · nlinarith [mul_nonneg (show 0 ≤ -x-a by linarith) (show 0 ≤ -x+a by linarith)]
      · have hx : a < x := lt_of_not_ge (fun hx => h ⟨h₁,hx⟩)
        nlinarith [mul_nonneg (show 0 ≤ x-a by linarith) (show 0 ≤ x+a by linarith)]
  have hv : (∫ x, d x) = 4*a^3/3 := by
    rw [show (∫ x, d x) = ∫ x in I, a^2-x^2 from integral_indicator hI]
    change (∫ x in Icc (-a) a, a^2-x^2) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -a ≤ a),
      intervalIntegral.integral_sub (by fun_prop) (by fun_prop), intervalIntegral.integral_const,
      integral_pow]
    simp only [smul_eq_mul]
    ring
  have hle : (∫ x, d x ∂ν) ≤ 4*a^3/3 := by
    rw [← hv]
    exact integral_mono_measure hcap
      (Filter.Eventually.of_forall fun x => (hd x).symm ▸ le_max_right _ _) hdint
  have hpen : (fun x : ℝ => max (x^2-a^2) 0) = fun x => (x^2-a^2) + d x := by
    funext x
    rw [hd]
    rcases le_total (x^2) (a^2) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
  rw [hpen, integral_add (h2.sub (integrable_const _)) (hdint.mono_measure hcap),
    integral_sub h2 (integrable_const _), integral_const, hm, smul_eq_mul]
  linarith

#check Measure.eq_of_le_of_measure_univ_eq
#check Measure.ext_of_le_of_measure_univ_le
#check Measure.ext_of_le_of_measure_univ_le'
#check Measure.ext_iff_of_iUnion_eq_univ
#check MeasureTheory.charFun_apply
#check MeasureTheory.charFun_map
#check MeasureTheory.charFun_map_inner
#check MeasureTheory.integral_pow
#check MeasureTheory.integral_indicator
#check ContinuousOn.integrableOn_compact
```
