```lean
open Set MeasureTheory
open scoped ENNReal

namespace FiniteRestart

noncomputable def pulse (ν r s : ℝ) : ℝ → ℝ :=
  (Ioi s).indicator (fun t => r * Real.exp (-(ν * r^2) * (t - s)))

theorem pulse_nonneg {r : ℝ} (hr : 0 ≤ r) (ν s t : ℝ) : 0 ≤ pulse ν r s t := by
  by_cases ht : t ∈ Ioi s
  · simpa only [pulse, indicator_of_mem ht] using
      mul_nonneg hr (Real.exp_pos (-(ν * r^2) * (t - s))).le
  · simp [pulse, ht]

theorem pulse_joint {α : Type*} [MeasurableSpace α] (ν : ℝ)
    {r s : α → ℝ} (hr : Measurable r) (hs : Measurable s) :
    Measurable (fun z : α × ℝ => pulse ν (r z.1) (s z.1) z.2) := by
  let S := {z : α × ℝ | s z.1 < z.2}
  have hS : MeasurableSet S := measurableSet_lt (hs.comp measurable_fst) measurable_snd
  let g := fun z : α × ℝ =>
    r z.1 * Real.exp (-(ν * (r z.1)^2) * (z.2 - s z.1))
  have hg : Measurable g := by dsimp [g]; fun_prop
  have heq : (fun z : α × ℝ => pulse ν (r z.1) (s z.1) z.2) = S.indicator g := by
    funext z
    by_cases hz : s z.1 < z.2 <;> simp [pulse, S, g, Set.mem_Ioi, hz]
  rw [heq]
  exact hg.indicator hS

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
        field_simp [hν.ne', hr.ne']

theorem pulse_pair_integral {ν r q : ℝ} (hν : 0 < ν) (hr : 0 < r) (hq : 0 < q)
    (s b : ℝ) :
    Integrable (fun t => pulse ν r s t * pulse ν q b t) ∧
    (∫ t : ℝ, pulse ν r s t * pulse ν q b t) ≤ 1 / (2 * ν) := by
  obtain ⟨hi, hv⟩ := pulse_sq_integral hν hr s
  obtain ⟨hj, hw⟩ := pulse_sq_integral hν hq b
  have hm (r s : ℝ) : Measurable (pulse ν r s) := by
    unfold pulse
    exact (show Continuous (fun t : ℝ => r * Real.exp (-(ν*r^2)*(t-s))) by
      fun_prop).measurable.indicator measurableSet_Ioi
  have hdom (t : ℝ) : pulse ν r s t * pulse ν q b t ≤
      (1/2 : ℝ) * ((pulse ν r s t)^2 + (pulse ν q b t)^2) := by
    nlinarith only [sq_nonneg (pulse ν r s t - pulse ν q b t)]
  have hi' : Integrable
      (fun t => (1/2 : ℝ) * ((pulse ν r s t)^2 + (pulse ν q b t)^2)) :=
    (hi.add hj).const_mul _
  have hp : Integrable (fun t => pulse ν r s t * pulse ν q b t) := by
    apply hi'.mono' ((hm r s).mul (hm q b)).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro t
    change ‖pulse ν r s t * pulse ν q b t‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (pulse_nonneg hr.le ν s t) (pulse_nonneg hq.le ν b t))]
    exact hdom t
  refine ⟨hp, ?_⟩
  calc
    _ ≤ _ := integral_mono hp hi' hdom
    _ = _ := by rw [integral_const_mul, integral_add hi hj, hv, hw]; ring

theorem mixture_sq_bound {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (F : α → ℝ → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) (c : ℝ≥0∞)
    (hp : ∀ x y, (∫⁻ t : ℝ, F x t * F y t) ≤ c) :
    (∫⁻ t : ℝ, (∫⁻ x, F x t ∂μ)^2) ≤ c * (μ univ)^2 := by
  let J := fun t => ∫⁻ x, F x t ∂μ
  have hswap : Measurable (fun z : ℝ × α => F z.2 z.1) :=
    hF.comp (measurable_snd.prodMk measurable_fst)
  have hrow (t : ℝ) : Measurable (fun x => F x t) :=
    hF.comp (measurable_id.prodMk measurable_const)
  have hcol (x : α) : Measurable (F x) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hJ : Measurable J := hswap.lintegral_prod_right'
  calc
    _ = ∫⁻ t : ℝ, ∫⁻ x, F x t * J t ∂μ := by
      apply lintegral_congr
      intro t
      rw [lintegral_mul_const _ (hrow t), pow_two]
    _ = ∫⁻ x, ∫⁻ t : ℝ, F x t * J t ∂volume ∂μ :=
      lintegral_lintegral_swap (f := fun t x => F x t * J t)
        (hswap.mul (hJ.comp measurable_fst)).aemeasurable
    _ ≤ ∫⁻ _x, ∫⁻ _y, c ∂μ ∂μ := by
      apply lintegral_mono
      intro x
      calc
        _ = ∫⁻ t : ℝ, ∫⁻ y, F x t * F y t ∂μ := by
          apply lintegral_congr
          intro t
          exact (lintegral_const_mul _ (hrow t)).symm
        _ = ∫⁻ y, ∫⁻ t : ℝ, F x t * F y t ∂volume ∂μ :=
          lintegral_lintegral_swap (f := fun t y => F x t * F y t)
            (((hcol x).comp measurable_fst).mul hswap).aemeasurable
        _ ≤ _ := lintegral_mono (hp x)
    _ = _ := by simp [pow_two, mul_assoc]

theorem infinite_restart_cost_sq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] {ν : ℝ} (hν : 0 < ν)
    {r s : α → ℝ} (hr : Measurable r) (hs : Measurable s) (hpos : ∀ x, 0 < r x) :
    (∫⁻ t : ℝ, (∫⁻ x, ENNReal.ofReal (pulse ν (r x) (s x) t) ∂μ)^2) ≤
      ENNReal.ofReal (1 / (2 * ν)) * (μ univ)^2 := by
  refine mixture_sq_bound μ (fun x t => ENNReal.ofReal (pulse ν (r x) (s x) t)) ?_ _ ?_
  · exact ENNReal.measurable_ofReal.comp (pulse_joint ν hr hs)
  intro x y
  obtain ⟨hi, hle⟩ := pulse_pair_integral hν (hpos x) (hpos y) (s x) (s y)
  let U := pulse ν (r x) (s x)
  let V := pulse ν (r y) (s y)
  have hu (t : ℝ) : 0 ≤ U t := pulse_nonneg (hpos x).le ν (s x) t
  have hv (t : ℝ) : 0 ≤ V t := pulse_nonneg (hpos y).le ν (s y) t
  calc
    _ = ∫⁻ t : ℝ, ENNReal.ofReal (U t * V t) :=
      lintegral_congr fun t => (ENNReal.ofReal_mul (hu t)).symm
    _ = ENNReal.ofReal (∫ t : ℝ, U t * V t) :=
      (ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall fun t => mul_nonneg (hu t) (hv t))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hle

end FiniteRestart
```
