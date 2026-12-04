```lean
example : (Measure.euclideanHausdorffMeasure 2 : Measure (EuclideanSpace ℝ (Fin 2))) =
    volume := by
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  rw [← hd]
  exact?

#check MeasurableEquiv.finTwoArrow
#check MeasurableEquiv.finTwoArrow_apply
#check volume_preserving_finTwoArrow
#check measurePreserving_finTwoArrow
#check MeasurePreserving.symm
#check MeasurePreserving.measure_preimage_emb
#check MeasurableEquiv.map_apply
#check MeasurableEquiv.measurePreserving_symm
#check PiLp.volume_preserving_ofLp
#check PiLp.measurableEquiv
#check MeasurableEquiv.volume_preserving_finTwoArrow
#check MeasureTheory.MeasurePreserving.finTwoArrow
#check EuclideanSpace.norm_sq_eq
#check EuclideanSpace.real_norm_sq_eq
#check real_inner_self_eq_norm_sq
#check real_inner_comm
#check norm_sub_rev
#check dist_eq_norm
#check PiLp.sub_apply
#check EuclideanSpace.norm_eq
#check finrank_euclideanSpace
#check WithLp.ofLp_toLp
#check WithLp.toLp_ofLp
#check Real.sqrt_sq_eq_abs
#check ENNReal.toReal_le_toReal
```
