```lean
#check Measure.euclideanHausdorffMeasure
#check MeasureTheory.Measure.addHaar_preimage_linearEquiv
#check MeasureTheory.Measure.addHaar_image_linearEquiv
#check MeasureTheory.Measure.map_linearMap_addHaar_pi
#check MeasureTheory.Measure.addHaar_image_linearMap
#check MeasureTheory.Measure.euclideanHausdorffMeasure_eq_volume
#check MeasureTheory.Measure.euclideanHausdorffMeasure_eq_volume_of_finrank
#check Isometry.euclideanHausdorffMeasure_image
#check LinearIsometry.euclideanHausdorffMeasure_image
#check LinearEquiv.det
#check MeasureTheory.Measure.volume_eq_prod
#check ContinuousLinearMap.toLinearMap
#check Submodule.orthogonalProjectionOnto

-- The two Euclidean quotient planes are identified through a chart. Find
-- the Mathlib measure-change laws needed to compare their area units.
example (e : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (S : Set (ℝ × ℝ)) :
    volume (e '' S) = ENNReal.ofReal (abs (LinearMap.det e.toLinearMap)) * volume S := by
  exact?

example (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasureSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    (e : E →ₗᵢ[ℝ] Space) (S : Set E) :
    Measure.euclideanHausdorffMeasure 2 (e '' S) =
      Measure.euclideanHausdorffMeasure 2 S := by
  exact?
```
