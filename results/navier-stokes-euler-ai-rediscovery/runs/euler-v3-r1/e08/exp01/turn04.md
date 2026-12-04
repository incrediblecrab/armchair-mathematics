```lean
namespace AncientAxis

abbrev CylSpace := ℂ × ℝ

theorem cylinder_volume {ρ L : ℝ} (hρ : 0 ≤ ρ) (hL : 0 ≤ L) :
    (volume : Measure CylSpace).real
        (Metric.closedBall (0 : ℂ) ρ ×ˢ Icc (-L) L) =
      2 * Real.pi * L * ρ ^ 2 := by
  simp [Measure.real, volume_prod, Measure.prod_prod, Complex.volume_closedBall,
    Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hρ, ENNReal.toReal_ofReal Real.pi_pos.le,
    ENNReal.toReal_ofReal (show 0 ≤ L - -L by linarith)] <;> ring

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

#check Complex.volume_closedBall
#check Complex.volume_ball
#check EuclideanSpace.volume_closedBall_fin_two
#check integrable_prod_iff'
#check intervalIntegrable_iff_integrableOn_Ioc_of_le
#check MeasureTheory.Integrable.integral_prod_left
#check MeasureTheory.Integrable.integral_prod_right
#check MeasureTheory.StronglyMeasurable.integral_prod_left
#check MeasureTheory.StronglyMeasurable.integral_prod_right
#check MeasureTheory.integrableOn_const
#check MeasureTheory.integral_mono_measure
#check MeasureTheory.integrable_map_measure
#check MeasureTheory.integral_map

end AncientAxis
```
