```lean
open scoped ENNReal

theorem flatXray_projection_domination
    (u : Space) (hu : ‖u‖ = 1)
    (Q : EuclideanSpace ℝ (Fin 2) → Space) (hQ : Isometry Q)
    (hperp : ∀ x, inner ℝ u (Q x) = 0)
    (μ : Measure Space)
    (hframe : MeasurePreserving
      (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => Q z.1 + z.2 • u)
      ((Measure.euclideanHausdorffMeasure 2).prod volume) μ)
    (f : Space → ℝ≥0∞) (hf : Measurable f)
    (hline : ∀ p : Space, inner ℝ p u = 0 → (∫⁻ t : ℝ, f (p + t • u)) ≤ 1) :
    Measure.map (projection u) (μ.withDensity f) ≤
      Measure.euclideanHausdorffMeasure 2 := by
  classical
  let E := EuclideanSpace ℝ (Fin 2)
  let ν : Measure E := Measure.euclideanHausdorffMeasure 2
  let F : E × ℝ → Space := fun z => Q z.1 + z.2 • u
  have hF : MeasurePreserving F (ν.prod volume) μ := hframe
  have hπ : Measurable (projection u) := by
    unfold projection
    fun_prop
  have hcancel (x : E) (t : ℝ) : projection u (F (x, t)) = Q x := by
    simp [F, projection, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, hperp]
  refine Measure.le_iff.mpr ?_
  intro B hB
  let G := (projection u ⁻¹' B).indicator f
  have hG : Measurable G := hf.indicator (hπ hB)
  calc
    (Measure.map (projection u) (μ.withDensity f)) B = ∫⁻ z, G z ∂μ := by
      rw [Measure.map_apply hπ hB, withDensity_apply _ (hπ hB)]
      exact (lintegral_indicator (hπ hB) _).symm
    _ = ∫⁻ z, G (F z) ∂ν.prod volume := by
      rw [← hF.map_eq, lintegral_map hG hF.measurable]
    _ = ∫⁻ x, ∫⁻ t : ℝ, G (F (x, t)) ∂volume ∂ν :=
      lintegral_prod _ (hG.comp hF.measurable).aemeasurable
    _ ≤ ∫⁻ x, (Q ⁻¹' B).indicator (fun _ => (1 : ℝ≥0∞)) x ∂ν := by
      apply lintegral_mono
      intro x
      by_cases hx : Q x ∈ B
      · have hp : inner ℝ (Q x) u = 0 := by rw [real_inner_comm, hperp]
        simpa [G, Set.indicator, Set.mem_preimage, hcancel, hx] using hline (Q x) hp
      · simp [G, Set.indicator, Set.mem_preimage, hcancel, hx]
    _ = ν (Q ⁻¹' B) := by
      rw [lintegral_indicator (hQ.continuous.measurable hB)]
      simp
    _ = Measure.euclideanHausdorffMeasure 2 (Q '' (Q ⁻¹' B)) := by
      dsimp only [ν]
      symm
      first
      | exact hQ.euclideanHausdorffMeasure_image _ _
      | exact hQ.euclideanHausdorffMeasure_image _
      | simp [Measure.euclideanHausdorffMeasure, Measure.smul_apply,
          hQ.hausdorffMeasure_image]
    _ ≤ Measure.euclideanHausdorffMeasure 2 B :=
      measure_mono (Set.image_preimage_subset Q B)

#find MeasurePreserving
  (_ : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) → EuclideanSpace ℝ (Fin 2) × ℝ) _ _
#find MeasurePreserving (_ : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)) _ _
#find Measure.euclideanHausdorffMeasure _ = volume
#find ‖_‖ = ‖_‖ → ∃ e : _ ≃ₗᵢ[ℝ] _, e _ = _
```
