```lean
open Set MeasureTheory

namespace FiniteRestart

noncomputable def pulse (ν r s : ℝ) : ℝ → ℝ :=
  (Ioi s).indicator (fun t => r * Real.exp (-(ν * r^2) * (t - s)))

theorem pulse_measurable (ν r s : ℝ) : Measurable (pulse ν r s) := by
  unfold pulse
  exact (show Continuous (fun t : ℝ => r * Real.exp (-(ν * r^2) * (t - s))) by
    fun_prop).measurable.indicator measurableSet_Ioi

theorem pulse_nonneg {r : ℝ} (hr : 0 ≤ r) (ν s t : ℝ) : 0 ≤ pulse ν r s t := by
  by_cases ht : t ∈ Ioi s
  · simpa only [pulse, indicator_of_mem ht] using
      mul_nonneg hr (Real.exp_pos (-(ν * r^2) * (t - s))).le
  · simp [pulse, ht]

theorem pulse_sq_integral {ν r : ℝ} (hν : 0 < ν) (hr : 0 < r) (s : ℝ) :
    Integrable (fun t => (pulse ν r s t)^2) ∧
    (∫ t : ℝ, (pulse ν r s t)^2) = 1 / (2 * ν) := by
  let c := -(2 * ν * r^2)
  have hc : c < 0 := by
    dsimp [c]
    exact neg_lt_zero.mpr (by positivity)
  have hind : (fun t => (pulse ν r s t)^2) =
      (Ioi s).indicator (fun t => (r^2 * Real.exp (-(c*s))) * Real.exp (c*t)) := by
    funext t
    by_cases ht : t ∈ Ioi s
    · simp only [pulse, indicator_of_mem ht]
      have hex : -(ν*r^2)*(t-s) + -(ν*r^2)*(t-s) = -(c*s) + c*t := by
        dsimp [c]
        ring
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add, hex, Real.exp_add, mul_assoc (r^2)]
    · simp [pulse, ht]
  rw [hind]
  constructor
  · exact (integrable_indicator_iff measurableSet_Ioi).2
      ((integrableOn_exp_mul_Ioi hc s).const_mul _)
  · rw [integral_indicator measurableSet_Ioi, integral_const_mul, integral_exp_mul_Ioi hc]
    calc
      _ = -(r^2 * (Real.exp (-(c*s)) * Real.exp (c*s))) / c := by ring
      _ = _ := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        dsimp [c]
        field_simp [hν.ne', hr.ne'] <;> ring

theorem pulse_pair_integral {ν r q : ℝ} (hν : 0 < ν) (hr : 0 < r) (hq : 0 < q)
    (s b : ℝ) :
    Integrable (fun t => pulse ν r s t * pulse ν q b t) ∧
    (∫ t : ℝ, pulse ν r s t * pulse ν q b t) ≤ 1 / (2 * ν) := by
  obtain ⟨hi, hv⟩ := pulse_sq_integral hν hr s
  obtain ⟨hj, hw⟩ := pulse_sq_integral hν hq b
  have hdom (t : ℝ) : pulse ν r s t * pulse ν q b t ≤
      (1/2 : ℝ) * ((pulse ν r s t)^2 + (pulse ν q b t)^2) := by
    nlinarith only [sq_nonneg (pulse ν r s t - pulse ν q b t)]
  have hi' : Integrable
      (fun t => (1/2 : ℝ) * ((pulse ν r s t)^2 + (pulse ν q b t)^2)) :=
    (hi.add hj).const_mul _
  have hp : Integrable (fun t => pulse ν r s t * pulse ν q b t) := by
    apply hi'.mono' ((pulse_measurable ν r s).mul (pulse_measurable ν q b)).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (pulse_nonneg hr.le ν s t) (pulse_nonneg hq.le ν b t))]
    exact hdom t
  refine ⟨hp, ?_⟩
  calc
    _ ≤ _ := integral_mono hp hi' hdom
    _ = _ := by rw [integral_const_mul, integral_add hi hj, hv, hw]; ring

#check MeasureTheory.lintegral_const_mul
#check MeasureTheory.lintegral_mul_const
#check MeasureTheory.ofReal_integral_eq_lintegral_ofReal
#check MeasureTheory.eLpNorm_mono_ae

end FiniteRestart
```
