```lean
abbrev SweepPlane := EuclideanSpace ℝ (Fin 2)

theorem sweep_plane_submeasure (plane : SweepPlane → Space) (hp : Isometry plane) :
    Measure.map plane volume ≤ Measure.euclideanHausdorffMeasure 2 := by
  have H : Measure.euclideanHausdorffMeasure (Module.finrank ℝ SweepPlane) =
      (volume : Measure SweepPlane) := InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  have Hv : (Measure.euclideanHausdorffMeasure 2 : Measure SweepPlane) = volume := by
    simpa [SweepPlane] using H
  refine Measure.le_iff.mpr (fun s hs => ?_)
  rw [Measure.map_apply hp.continuous.measurable hs,← Hv,
    ← hp.euclideanHausdorffMeasure_image (plane ⁻¹' s)]
  exact measure_mono (image_preimage_subset plane s)

theorem sweep_projection_fubini (u : Space)
    (chart : SweepPlane × ℝ ≃ᵐ Space)
    (hc : MeasurePreserving chart (volume.prod volume) volume)
    (plane : SweepPlane → Space) (hp : Isometry plane)
    (hproj : ∀ p t, projection u (chart (p,t)) = plane p)
    (ρ : Space → ℝ≥0∞) (hρ : Measurable ρ)
    (hline : ∀ p, (∫⁻ t : ℝ, ρ (chart (p,t))) ≤ 1) :
    Measure.map (projection u) (volume.withDensity ρ) ≤
      Measure.euclideanHausdorffMeasure 2 := by
  apply le_trans _ (sweep_plane_submeasure plane hp)
  have hm : Measurable (projection u) := by unfold projection; fun_prop
  refine Measure.le_iff.mpr (fun s hs => ?_)
  rw [Measure.map_apply hm hs, Measure.map_apply hp.continuous.measurable hs,
    withDensity_apply _ (hm hs)]
  let f := (projection u ⁻¹' s).indicator ρ
  have hf : Measurable f := hρ.indicator (hm hs)
  rw [← lintegral_indicator (hm hs)]
  change (∫⁻ z, f z) ≤ _
  rw [← hc.lintegral_comp_emb chart.measurableEmbedding f,
    lintegral_prod _ (hf.comp chart.measurable).aemeasurable]
  calc
    _ ≤ ∫⁻ p, (plane ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) p := by
      apply lintegral_mono
      intro p
      by_cases h : plane p ∈ s
      · rw [indicator_of_mem (show p ∈ plane ⁻¹' s from h)]
        apply le_trans _ (hline p)
        apply lintegral_mono
        intro t
        have hmem : chart (p,t) ∈ projection u ⁻¹' s := by
          change projection u (chart (p,t)) ∈ s
          rwa [hproj]
        exact le_of_eq (indicator_of_mem hmem ρ)
      · rw [indicator_of_notMem (show p ∉ plane ⁻¹' s from h)]
        have hz (t : ℝ) : f (chart (p,t)) = 0 := by
          apply indicator_of_notMem
          change projection u (chart (p,t)) ∉ s
          rwa [hproj]
        simp_rw [hz]
        simp
    _ = _ := by simp [lintegral_indicator (hp.continuous.measurable hs)]

theorem sweep_cover_priced {K : Set Space} {m : ℕ} (c : Fin m → Cylinder)
    (hc : Covers K c) (ρ : Space → ℝ≥0∞) (hρ : Measurable ρ)
    (J : ℝ) (hJ : ENNReal.ofReal (J/4) ≤ volume.withDensity ρ K)
    (charts : ∀ i, ∃ (e : SweepPlane × ℝ ≃ᵐ Space) (p : SweepPlane → Space),
      MeasurePreserving e (volume.prod volume) volume ∧ Isometry p ∧
      (∀ y t, projection (c i).axis (e (y,t)) = p y) ∧
      (∀ y, (∫⁻ t : ℝ, ρ (e (y,t))) ≤ 1)) :
    J/4 ≤ totalArea c := by
  have H := hJ.trans (cover_bound_of_dominated_projections hc (volume.withDensity ρ)
    (by
      intro i
      obtain ⟨e,p,he,hp,hpr,hl⟩ := charts i
      exact sweep_projection_fubini _ e he p hp hpr ρ hρ hl))
  have hpos : 0 ≤ totalArea c := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  exact (ENNReal.ofReal_le_ofReal_iff hpos).mp H
```
