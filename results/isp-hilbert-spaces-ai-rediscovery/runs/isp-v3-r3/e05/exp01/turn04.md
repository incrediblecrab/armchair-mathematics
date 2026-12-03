```lean
open MeasureTheory

#check AddCircle.haarAddCircle
#check ContinuousMap.integralCLM
#check ContinuousMap.integral_clm
#check ContinuousMap.integral_apply
#check ContinuousMap.mulRight
#check ContinuousLinearMap.mulRight
#check fourier_add
#check fourier_neg
#check fourier_apply
#check fourierCoeff_eq_intervalIntegral
#check ContinuousMap.hasSum_apply
#check HasSum.mapL
#check hasSum_fourier_series_apply_of_summable

section
variable {p : ℝ} [Fact (0 < p)]

example (n : ℤ) (f : C(AddCircle p, ℂ)) : ℂ := by
  let c := fourierCoeff (f : AddCircle p → ℂ) n
  unfold fourierCoeff at c
  trace_state
  exact c

example (k : ℤ) : Continuous (fun f : C(AddCircle p, ℂ) => fourierCoeff (⇑f) k) := by
  exact?

example (n : ℤ) : ‖(fourier n : C(AddCircle p, ℂ))‖ ≤ 1 := by
  exact?

example (i j : ℤ) (x : AddCircle p) :
    fourier (i + j) x = fourier i x * fourier j x := by
  exact?

end
```
