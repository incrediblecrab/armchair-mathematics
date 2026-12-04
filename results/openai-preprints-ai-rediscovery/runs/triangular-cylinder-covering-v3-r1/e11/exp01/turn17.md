```lean
theorem sweep_projection_fubini {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [SFinite μ] (u : Space)
    (chart : E × ℝ ≃ᵐ Space)
    (hc : MeasurePreserving chart (μ.prod volume) volume)
    (plane : E → Space) (hp : Measurable plane)
    (hproj : ∀ p t, projection u (chart (p,t)) = plane p)
    (ρ : Space → ℝ≥0∞) (hρ : Measurable ρ)
    (hline : ∀ p, (∫⁻ t : ℝ, ρ (chart (p,t))) ≤ 1) :
    Measure.map (projection u) (volume.withDensity ρ) ≤ Measure.map plane μ := by
  have hm : Measurable (projection u) := by unfold projection; fun_prop
  refine Measure.le_iff.mpr (fun s hs => ?_)
  rw [Measure.map_apply hm hs, Measure.map_apply hp hs,
    Measure.withDensity_apply _ (hm hs)]
  let f := (projection u ⁻¹' s).indicator ρ
  have hf : Measurable f := hρ.indicator (hm hs)
  rw [← lintegral_indicator (hm hs)]
  change (∫⁻ z, f z) ≤ _
  rw [← hc.lintegral_comp_emb chart.measurableEmbedding,
    lintegral_prod _ (hf.comp chart.measurable).aemeasurable]
  calc
    _ ≤ ∫⁻ p, (plane ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) p ∂μ := by
      apply lintegral_mono
      intro p
      by_cases h : plane p ∈ s
      · rw [indicator_of_mem (show p ∈ plane ⁻¹' s from h)]
        apply le_trans _ (hline p)
        apply lintegral_mono
        intro t
        exact le_of_eq (indicator_of_mem
          (show chart (p,t) ∈ projection u ⁻¹' s from (hproj p t) ▸ h) ρ)
      · rw [indicator_of_notMem (show p ∉ plane ⁻¹' s from h)]
        have hz (t : ℝ) : f (chart (p,t)) = 0 :=
          indicator_of_notMem (show chart (p,t) ∉ projection u ⁻¹' s from
            fun h' => h ((hproj p t) ▸ h')) ρ
        simp_rw [hz]
        simp
    _ = _ := by simp [lintegral_indicator (hp hs)]

abbrev SweepPlane := EuclideanSpace ℝ (Fin 2)

#check MeasureTheory.Measure.euclideanHausdorffMeasure_def
#check MeasureTheory.Measure.hausdorffMeasure
#check Isometry.hausdorffMeasure_image
#check Isometry.euclideanHausdorffMeasure_image
#check MeasureTheory.Measure.euclideanHausdorffMeasure_apply
#check MeasureTheory.Measure.euclideanHausdorffMeasure_eq
#check EuclideanSpace.volume_preserving_measurableEquiv
#check EuclideanSpace.volume_preserving_measurableEquivToLp
#check MeasureTheory.volume_preserving_piFinSuccAbove
#check MeasureTheory.measurePreserving_piFinSuccAbove
#check MeasurableEquiv.piFinSuccAbove
#check Submodule.orthogonalProjectionOnto

example : (Measure.euclideanHausdorffMeasure (Module.finrank ℝ SweepPlane) :
    Measure SweepPlane) = volume := by exact?

example (f : SweepPlane → Space) (hf : Isometry f) (s : Set SweepPlane) :
    Measure.euclideanHausdorffMeasure 2 (f '' s) =
      Measure.euclideanHausdorffMeasure 2 s := by exact?
```
