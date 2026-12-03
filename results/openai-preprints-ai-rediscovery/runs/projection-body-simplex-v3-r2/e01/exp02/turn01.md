```lean
#check stdSimplex
#check convexHull_basis
#check convexHull_range_basis
#check EuclideanSpace.volume_preserving_measurableEquiv
#check EuclideanSpace.volume_preserving_toLp
#check MeasureTheory.Measure.volume_stdSimplex
#check MeasureTheory.volume_stdSimplex
#check Affine.Simplex.volume
#check Matrix.det_one_add_mul_comm
#check Matrix.det_one_add_replicateCol_mul_replicateRow
#check Matrix.det_one_add_vecMulVec
#check Matrix.det_add_one
#find (volume (convexHull ℝ _)) = _
#find (volume {x : Fin _ → ℝ | _}) = _
#find (1 + _ * _ : Matrix _ _ ℝ).det = _
#find (Matrix.vecMulVec _ _ + 1 : Matrix _ _ ℝ).det = _
```
