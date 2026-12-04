```lean
open Set MeasureTheory

lemma ridgePlane_rescale {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    volume ((fun p : ℝ × ℝ => (a*p.1,b*p.2)) ⁻¹' E) =
      (ENNReal.ofReal |b⁻¹| * ENNReal.ofReal |a⁻¹|) * volume E := by
  let f := fun t : ℝ => volume ((Prod.mk t) ⁻¹' E)
  have hf : Measurable f := by
    exact measurable_measure_prodMk_left hE
  have hm : Measurable (fun p : ℝ × ℝ => (a*p.1,b*p.2)) := by fun_prop
  change ((volume : Measure ℝ).prod volume) _ = _ * ((volume : Measure ℝ).prod volume) E
  rw [Measure.prod_apply (hm hE), Measure.prod_apply hE]
  calc
    _ = ∫⁻ t : ℝ, ENNReal.ofReal |b⁻¹| * f (a*t) := by
      apply lintegral_congr
      intro t
      exact Real.volume_preimage_mul_left hb ((Prod.mk (a*t)) ⁻¹' E)
    _ = ENNReal.ofReal |b⁻¹| * ∫⁻ t : ℝ, f (a*t) := by
      rw [lintegral_const_mul _ (hf.comp (by fun_prop : Measurable (fun t : ℝ => a*t)))]
    _ = _ := by
      rw [← lintegral_map hf (by fun_prop : Measurable (fun t : ℝ => a*t)),
        Real.map_volume_mul_left ha, lintegral_smul_measure]
      simp only [smul_eq_mul, mul_assoc, f]

lemma ridgeIsometry_area (F : EuclideanSpace ℝ (Fin 2) → Space)
    (hF : Isometry F) (E : Set (EuclideanSpace ℝ (Fin 2))) :
    Measure.euclideanHausdorffMeasure 2 (F '' E) = volume E := by
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]
  unfold Measure.euclideanHausdorffMeasure
  simp only [Measure.smul_apply]
  rw [hF.hausdorffMeasure_image (Or.inl (by positivity)) E]

#check MeasurableEquiv.finTwoArrow
#check volume_preserving_finTwoArrow
#check measurePreserving_finTwoArrow
#check measurePreserving_piFinSuccAbove
#check volume_preserving_piFinSuccAbove
#check PiLp.volume_preserving_ofLp
#check EuclideanSpace.dist_eq
#check EuclideanSpace.norm_eq
#check Isometry.of_dist_eq
```
