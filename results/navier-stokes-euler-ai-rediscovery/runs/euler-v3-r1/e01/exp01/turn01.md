```lean
#check integrable_one_add_norm
#check MeasureTheory.integrable_one_add_norm
#find Integrable (fun x : _ => (1 + ‖x‖) ^ (-_ : ℝ)) _
#check MeasureTheory.memLp_two_iff_integrable_sq
#check MeasureTheory.memLp_two_iff_integrable_sq_norm
#check MeasureTheory.Integrable.mono'
#check MeasureTheory.Integrable.const_mul
#check ContDiff.continuous_iteratedFDeriv
#check norm_iteratedFDeriv_zero
#check Real.rpow_neg
#check Real.rpow_natCast
#check finrank_euclideanSpace

example {s : ℝ} (hs : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) < s) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) => (1 + ‖x‖) ^ (-s)) := by
  exact?
```
