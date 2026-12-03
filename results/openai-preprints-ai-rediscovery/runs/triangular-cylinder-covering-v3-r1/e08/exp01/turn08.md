```lean
open scoped ENNReal

theorem corner_complement_integral (H : ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z : ℝ in Icc 0 H, f (H-z)) = ∫⁻ w : ℝ in Icc 0 H, f w := by
  classical
  let g := (Icc 0 H).indicator f
  have hg : Measurable g := hf.indicator measurableSet_Icc
  have hp : MeasurePreserving (fun z : ℝ => H-z) volume volume := by
    exact?
  have he (z : ℝ) : (Icc 0 H).indicator (fun z : ℝ => f (H-z)) z = g (H-z) := by
    have hm : H-z ∈ Icc 0 H ↔ z ∈ Icc 0 H := by
      simp only [mem_Icc]
      constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith
    by_cases hz : z ∈ Icc 0 H <;> simp [g, Set.indicator, hm, hz]
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
  simp_rw [he]
  exact hp.lintegral_comp hg

#check Real.map_volume_mul_left
#check Real.map_volume_mul_right
#check lintegral_smul_measure
#check lintegral_map
```
