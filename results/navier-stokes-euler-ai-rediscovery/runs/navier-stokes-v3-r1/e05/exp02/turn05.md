```lean
namespace DyadicRestart

open Filter MeasureTheory Set
open scoped ENNReal Topology

theorem shell_damping {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {ρ : α → ℝ} (hm : Measurable ρ)
    {ν r t : ℝ} (hν : 0 ≤ ν) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hlo : ∀ᵐ y ∂μ, r ≤ ρ y) :
    Integrable (fun y => Real.exp (-(ν * (ρ y)^2 * t))) μ ∧
      (∫ y, Real.exp (-(ν * (ρ y)^2 * t)) ∂μ) ≤
        μ.real univ * Real.exp (-(ν * r^2 * t)) := by
  have hle : ∀ᵐ y ∂μ, Real.exp (-(ν * (ρ y)^2 * t)) ≤ Real.exp (-(ν * r^2 * t)) :=
    hlo.mono fun y hy => Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hy 2) hν) ht))
  have hi : Integrable (fun y => Real.exp (-(ν * (ρ y)^2 * t))) μ := by
    apply (integrable_const (Real.exp (-(ν * r^2 * t))) (μ := μ)).mono'
    · apply Measurable.aestronglyMeasurable
      fun_prop
    · filter_upwards [hle] with y hy
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hy
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ _y : α, Real.exp (-(ν * r^2 * t)) ∂μ :=
      integral_mono_ae hi (integrable_const _) hle
    _ = _ := by simp [smul_eq_mul]

theorem infinite_heat_bound_of_finite (b : ℕ → ℝ → ℝ)
    (hc : ∀ j, Continuous (b j)) (hn : ∀ j x, 0 ≤ b j x)
    {h D : ℝ} (hh : 0 ≤ h)
    (hfinite : ∀ n : ℕ, (∫ x in (0 : ℝ)..h, (∑ j ∈ Finset.range n, b j x)^2) ≤ D)
    (hs : ∀ x ∈ Ioc 0 h, Summable (fun j => b j x))
    (g : ℝ → ℝ) (hg : ∀ x ∈ Ioc 0 h, 0 ≤ g x ∧ g x ≤ ∑' j, b j x) :
    (∫⁻ x in Ioc 0 h, ENNReal.ofReal ((g x)^2)) ≤ ENNReal.ofReal D := by
  let p (n : ℕ) (x : ℝ) := ∑ j ∈ Finset.range n, b j x
  have hp (n : ℕ) (x : ℝ) : 0 ≤ p n x :=
    Finset.sum_nonneg fun j _ => hn j x
  have hcont (n : ℕ) : Continuous (fun x => (p n x)^2) := by
    unfold p
    fun_prop
  have hmeas (n : ℕ) : Measurable (fun x => ENNReal.ofReal ((p n x)^2)) :=
    (ENNReal.continuous_ofReal.comp (hcont n)).measurable
  have hmono : Monotone (fun n (x : ℝ) => ENNReal.ofReal ((p n x)^2)) := by
    apply monotone_nat_of_le_succ
    intro n x
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (hp n x)
    simp only [p, Finset.sum_range_succ]
    exact le_add_of_nonneg_right (hn n x)
  calc
    _ ≤ ∫⁻ x in Ioc 0 h, ⨆ n, ENNReal.ofReal ((p n x)^2) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (measurableSet_Ioc (a := 0) (b := h))] with x hx
      have hlim : Tendsto (fun n => p n x) atTop (𝓝 (∑' j, b j x)) :=
        (hs x hx).hasSum.tendsto_sum_nat
      calc
        _ ≤ ENNReal.ofReal ((∑' j, b j x)^2) :=
          ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hg x hx).1 (hg x hx).2 2)
        _ ≤ _ := le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp (hlim.pow 2))
          (fun n => le_iSup (fun k => ENNReal.ofReal ((p k x)^2)) n)
    _ = ⨆ n, ∫⁻ x in Ioc 0 h, ENNReal.ofReal ((p n x)^2) :=
      lintegral_iSup hmeas hmono
    _ ≤ _ := by
      apply iSup_le
      intro n
      have hi : IntegrableOn (fun x => (p n x)^2) (Ioc 0 h) :=
        (hcont n).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 h)] (fun x => (p n x)^2) :=
        Eventually.of_forall fun x => sq_nonneg _
      rw [← ofReal_integral_eq_lintegral_ofReal hi hnn]
      apply ENNReal.ofReal_le_ofReal
      simpa only [intervalIntegral.integral_of_le hh, p] using hfinite n

end DyadicRestart
```
