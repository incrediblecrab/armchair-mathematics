```lean
-- In a chart (height, test-axis coordinate, seam coordinate), E is
-- the medial cell shadow along the seam, and F is the full cell shadow
-- along the test axis. This step converts chord comparisons to areas.
lemma fan_length_from_chords {E F : Set ℝ} {k : ℝ} (hk : 0 ≤ k)
    (hc : IsCompact E)
    (hw : ∀ a ∈ E, ∀ b ∈ E, a ≤ b →
      ∃ s t : ℝ, Icc s t ⊆ F ∧ k*(b-a) ≤ t-s) :
    ENNReal.ofReal k * volume E ≤ volume F := by
  rcases E.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨a,ha⟩ : ∃ a, IsLeast E a := by
    first | exact hc.exists_isLeast h | exact?
  obtain ⟨b,hb⟩ : ∃ b, IsGreatest E b := by
    first | exact hc.exists_isGreatest h | exact?
  have hab : a ≤ b := ha.2 hb.1
  obtain ⟨s,t,hF,hwidth⟩ := hw a ha.1 b hb.1 hab
  have hE : E ⊆ Icc a b := fun x hx => ⟨ha.2 hx,hb.2 hx⟩
  calc
    _ ≤ ENNReal.ofReal k * volume (Icc a b) := by
      exact mul_le_mul_left' (measure_mono hE) _
    _ = ENNReal.ofReal (k*(b-a)) := by
      rw [Real.volume_Icc, ENNReal.ofReal_mul hk]
    _ ≤ ENNReal.ofReal (t-s) := ENNReal.ofReal_le_ofReal hwidth
    _ = volume (Icc s t) := Real.volume_Icc.symm
    _ ≤ _ := measure_mono hF

lemma fan_area_from_chords {E F : Set (ℝ × ℝ)} {k : ℝ} (hk : 0 ≤ k)
    (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hc : ∀ h : ℝ, IsCompact (Prod.mk h ⁻¹' E))
    (hw : ∀ h a : ℝ, (h,a) ∈ E → ∀ b : ℝ, (h,b) ∈ E → a ≤ b →
      ∃ s t : ℝ, Icc s t ⊆ Prod.mk h ⁻¹' F ∧ k*(b-a) ≤ t-s) :
    ENNReal.ofReal k * (volume.prod volume) E ≤ (volume.prod volume) F := by
  rw [Measure.prod_apply hE, Measure.prod_apply hF]
  calc
    _ = ∫⁻ h : ℝ, ENNReal.ofReal k * volume (Prod.mk h ⁻¹' E) := by
      first
      | exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      | rw [lintegral_const_mul _ (measurable_measure_prodMk_left hE)]
    _ ≤ _ := lintegral_mono fun h =>
      fan_length_from_chords hk (hc h) (hw h)
```
