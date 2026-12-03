```lean
/-- Use arclength `t` along an edge-parallel chord, starting at its endpoint
where the first varying barycentric coordinate vanishes. The two varying
coordinates, multiplied by the edge length `d`, are `t` and `l - t`. -/
theorem edgeFiber_capacity {l d : ℝ} (hl : 0 ≤ l) (hld : l ≤ d)
    {F G : Set ℝ} (hF : F ⊆ Icc 0 l)
    (hG : ∀ t ∈ G, t ≤ d / 2 ∧ l - t ≤ d / 2) :
    volume F + volume G ≤ ENNReal.ofReal d := by
  have hG' : G ⊆ Icc (l - d / 2) (d / 2) := by
    intro t ht
    obtain ⟨h₁, h₂⟩ := hG t ht
    exact ⟨by linarith, h₁⟩
  calc
    volume F + volume G ≤ volume (Icc (0 : ℝ) l) +
        volume (Icc (l - d / 2) (d / 2)) :=
      add_le_add (measure_mono hF) (measure_mono hG')
    _ = ENNReal.ofReal d := by
      simp only [Real.volume_Icc, sub_zero]
      rw [← ENNReal.ofReal_add hl (by linarith)]
      congr 1 <;> ring

#check MeasureTheory.Measure.addHaar_image_smul
#check MeasureTheory.Measure.addHaar_preimage_smul
#check MeasureTheory.measure_iUnion_fintype_le
#check MeasureTheory.measure_union_le
#check MeasureTheory.measure_sdiff
#check MeasureTheory.measure_preimage_add_right
#check AffineBasis.coord
#check AffineBasis.convexHull_eq_nonneg_coord
#check Module.finrank_euclideanSpace
```
