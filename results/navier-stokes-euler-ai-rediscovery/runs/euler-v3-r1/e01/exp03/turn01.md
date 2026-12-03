```lean
open Filter
open scoped Topology

abbrev GlueSpace := EuclideanSpace ℝ (Fin 3)

def glueHorizon (n : ℕ) : Set ℝ := Ici 0 ∩ Iio ((n : ℝ) + 1)

theorem glueHorizon_germ {n : ℕ} {t : ℝ} (ht : t ∈ glueHorizon n) :
    glueHorizon n =ᶠ[𝓝 t] Ici 0 := by
  filter_upwards [Iio_mem_nhds ht.2] with s hs
  apply propext
  exact ⟨fun h => h.1, fun h => ⟨h, hs⟩⟩

theorem glueStrip_germ {n : ℕ} {z : GlueSpace × ℝ} (ht : z.2 ∈ glueHorizon n) :
    ((univ : Set GlueSpace) ×ˢ glueHorizon n) =ᶠ[𝓝 z]
      ((univ : Set GlueSpace) ×ˢ Ici 0) := by
  have h : {w : GlueSpace × ℝ | w.2 < (n : ℝ) + 1} ∈ 𝓝 z :=
    (isOpen_lt continuous_snd continuous_const).mem_nhds ht.2
  filter_upwards [h] with w hw
  apply propext
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hw⟩⟩

#check derivWithin_congr_set
#check derivWithin_congr
#check ContDiffWithinAt.congr_set
#check ContDiffWithinAt.congr_of_eventuallyEq
#check ContDiffOn.congr
#check ContDiffOn.mono
#check Nat.le_ceil
#check exists_nat_gt
```
