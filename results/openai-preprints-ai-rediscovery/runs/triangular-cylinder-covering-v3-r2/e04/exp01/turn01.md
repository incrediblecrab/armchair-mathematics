```lean
open scoped ENNReal
open Set MeasureTheory

#check Measure.euclideanHausdorffMeasure
#find Measure.euclideanHausdorffMeasure _ = volume
#find _ = Measure.euclideanHausdorffMeasure _
#find Isometry _ → Measure.euclideanHausdorffMeasure _ (_ '' _) = _
#find Isometry _ → Measure.hausdorffMeasure _ (_ '' _) = _
#check EuclideanSpace.equiv
#check WithLp.toLp
#check WithLp.ofLp
#find MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ)) _ _
#find MeasurePreserving (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) _ _
#check MeasureTheory.measure_preimage_add
#check MeasureTheory.measurePreserving_add_left
#check Real.map_matrix_volume_pi_eq_smul_volume_pi
#check LinearMap.toMatrix'
#check LinearIsometryEquiv
#check EuclideanSpace.single
#check EuclideanSpace.basisFun
#find ‖_‖ = ‖_‖ → ∃ _ : _ ≃ₗᵢ[ℝ] _, _
#check MeasureTheory.measure_iUnion_fintype_le
```
