```lean
namespace AncientAxis

abbrev CylSpace := ℂ × ℝ

theorem cylinder_volume {ρ L : ℝ} (hρ : 0 ≤ ρ) (hL : 0 ≤ L) :
    (volume : Measure CylSpace).real
        (Metric.closedBall (0 : ℂ) ρ ×ˢ Icc (-L) L) =
      2 * Real.pi * L * ρ ^ 2 := by
  change (((volume : Measure ℂ).prod (volume : Measure ℝ))
    (Metric.closedBall (0 : ℂ) ρ ×ˢ Icc (-L) L)).toReal = _
  rw [Measure.prod_prod, Complex.volume_closedBall, Real.volume_Icc]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ,
    ENNReal.toReal_ofReal (show 0 ≤ L - -L by linarith)]
  change ρ ^ 2 * Real.pi * (L - -L) = _
  ring

theorem ancestor_split {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {F : Y → CylSpace} (hF : Measurable F) (hdom : Measure.map F μ ≤ volume)
    {q z : Y → ℝ} {d L M δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hq : ∀ y, δ ≤ |q y|)
    (hω : ∀ y, ‖(F y).1‖ * |q y| ≤ M / R)
    (hz : ∀ y, |z y| ≤ d) :
    ∃ S : Set Y, MeasurableSet S ∧
      (∀ y ∉ S, L - d ≤ |(F y).2 - z y|) ∧
      μ.real S ≤ 2 * Real.pi * L * (M / (δ * R)) ^ 2 := by
  let ρ := M / (δ * R)
  have hρ : 0 ≤ ρ := div_nonneg hM (mul_pos hδ hR).le
  let K := Metric.closedBall (0 : ℂ) ρ ×ˢ Icc (-L) L
  have hc : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hK : MeasurableSet K := hc.isClosed.measurableSet
  refine ⟨F ⁻¹' K, hF hK, ?_, ?_⟩
  · intro y hy
    have hr : ‖(F y).1‖ ≤ ρ := by
      apply (le_div_iff₀ (mul_pos hδ hR)).2
      rw [← mul_assoc]
      exact (le_div_iff₀ hR).mp
        ((mul_le_mul_of_nonneg_left (hq y) (norm_nonneg _)).trans (hω y))
    have hout : L < |(F y).2| := by
      by_contra! h
      exact hy ⟨by simpa using hr, abs_le.mp h⟩
    have ht : |(F y).2| ≤ |(F y).2 - z y| + |z y| := by
      simpa using abs_add_le ((F y).2 - z y) (z y)
    linarith only [ht, hz y, hout]
  · have hm : μ (F ⁻¹' K) ≤ volume K := by
      rw [← Measure.map_apply hF hK]
      exact hdom K
    have hreal := ENNReal.toReal_mono hc.measure_lt_top.ne hm
    change μ.real (F ⁻¹' K) ≤ (volume : Measure CylSpace).real K at hreal
    exact hreal.trans (cylinder_volume hρ hL).le

theorem pulled_slice_energy {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {F : Y → CylSpace} (hF : Measurable F) (hdom : Measure.map F μ ≤ volume)
    {W : CylSpace → ℝ} (hW : Measurable W)
    (hi : Integrable (fun x => W x ^ 2)) {E : ℝ} (he : (∫ x, W x ^ 2) ≤ E) :
    Integrable (fun y => W (F y) ^ 2) μ ∧ (∫ y, W (F y) ^ 2 ∂μ) ≤ E := by
  have hm : Measurable (fun x => W x ^ 2) := hW.pow_const 2
  constructor
  · exact (integrable_map_measure hm.aestronglyMeasurable hF.aemeasurable).mp
      (hi.mono_measure hdom)
  · rw [← integral_map hF.aemeasurable (hm.aestronglyMeasurable :
        AEStronglyMeasurable (fun x => W x ^ 2) (Measure.map F μ))]
    exact (integral_mono_measure hdom (Filter.Eventually.of_forall (fun x => sq_nonneg (W x)))
      hi).trans he

theorem axial_displacement_action {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] {a b E : ℝ} (hab : a < b)
    {w z : Y → ℝ → ℝ} (hmw : Measurable (Function.uncurry w))
    (hza : Measurable (fun y => z y a)) (hzb : Measurable (fun y => z y b))
    (cw : ∀ y, ContinuousOn (w y) (uIcc a b))
    (hz : ∀ y t, t ∈ uIcc a b → HasDerivAt (z y) (w y t) t)
    (hslice : ∀ t ∈ Icc a b, Integrable (fun y => w y t ^ 2) μ ∧
      (∫ y, w y t ^ 2 ∂μ) ≤ E) :
    Integrable (fun y => (z y b - z y a) ^ 2) μ ∧
      (∫ y, (z y b - z y a) ^ 2 ∂μ) ≤ E * (b - a) ^ 2 := by
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  let f : Y × ℝ → ℝ := fun k => w k.1 k.2 ^ 2
  have hf : Measurable f := hmw.pow_const 2
  have ht : ∀ᵐ t ∂ν, t ∈ Icc a b :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc a b) measurableSet_Ioc).mono
      (fun t h => ⟨h.1.le, h.2⟩)
  have hc : Integrable (fun _t : ℝ => E) ν := integrableOn_const
  have hg : StronglyMeasurable (fun t => ∫ y, f (y,t) ∂μ) :=
    StronglyMeasurable.integral_prod_left (f := fun y t => f (y,t)) hf.stronglyMeasurable
  have he : Integrable (fun t => ∫ y, f (y,t) ∂μ) ν := by
    apply hc.mono' hg.aestronglyMeasurable
    filter_upwards [ht] with t h
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun y => sq_nonneg (w y t)))]
    exact (hslice t h).2
  have hp : Integrable f (μ.prod ν) := by
    apply (integrable_prod_iff' hf.aestronglyMeasurable).2
    refine ⟨ht.mono (fun t h => (hslice t h).1), ?_⟩
    simpa only [f, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] using he
  have hmajor (y : Y) : (z y b - z y a) ^ 2 ≤ (b - a) * ∫ t, f (y,t) ∂ν := by
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt (hz y) (cw y).intervalIntegrable
    simpa only [hft, intervalIntegral.integral_of_le hab.le, f, ν] using
      VortexTube.projected_time_action hab (cw y)
  have hi := hp.integral_prod_left.const_mul (b - a)
  have hzI : Integrable (fun y => (z y b - z y a) ^ 2) μ := by
    apply hi.mono' ((hzb.sub hza).pow_const 2).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun y => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] using hmajor y)
  have hbnd := integral_mono_ae he hc (ht.mono (fun t h => (hslice t h).2))
  have hconst : (∫ _t : ℝ, E ∂ν) = (b - a) * E := by
    change (∫ _t in Ioc a b, E) = _
    rw [← intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_const, smul_eq_mul]
  refine ⟨hzI, ?_⟩
  calc
    (∫ y, (z y b - z y a) ^ 2 ∂μ) ≤ ∫ y, (b - a) * (∫ t, f (y,t) ∂ν) ∂μ :=
      integral_mono hzI hi hmajor
    _ = (b - a) * ∫ t, (∫ y, f (y,t) ∂μ) ∂ν := by
      rw [integral_const_mul, integral_integral_swap hp]
    _ ≤ (b - a) * ∫ _t : ℝ, E ∂ν := mul_le_mul_of_nonneg_left hbnd (sub_nonneg.mpr hab.le)
    _ = E * (b - a) ^ 2 := by rw [hconst]; ring

end AncientAxis
```
