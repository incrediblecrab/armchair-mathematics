```lean
noncomputable def sheetMap (a b c d : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  ((a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ).prod
   (c • LinearMap.fst ℝ ℝ ℝ + d • LinearMap.snd ℝ ℝ ℝ))

lemma sheetMap_apply (a b c d x t : ℝ) :
    sheetMap a b c d (x,t) = (a*x+b*t,c*x+d*t) := rfl

lemma sheetMap_det (a b c d : ℝ) :
    LinearMap.det (sheetMap a b c d) = a*d-b*c := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd, sheetMap,
    LinearEquiv.finTwoArrow]

#check MeasureTheory.measure_preimage_add_right
#check MeasureTheory.measure_preimage_add
#check MeasureTheory.measure_preimage_add_left
#check MeasureTheory.MeasurePreserving.measure_preimage
#check MeasureTheory.measurePreserving_add_right
#check MeasureTheory.measurePreserving_add_left
#check MeasureTheory.volume_Icc_pi
#check MeasureTheory.Measure.prod_prod
#check MeasureTheory.Measure.prod_apply
#check MeasureTheory.measure_union
#check MeasureTheory.measure_mono
#check ENNReal.ofReal_inv_of_pos
#check ENNReal.ofReal_le_ofReal
```

