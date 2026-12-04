```lean
-- Average over cutoff centers without a covering or an overlap constant.
private theorem strain_average_translate {k u : V → ℝ}
    (hi : Integrable (fun p : V × V => k (p.1 - p.2) * u p.2)
      ((volume : Measure V).prod volume)) :
    (∫ z, ∫ x, k (z - x) * u x) = (∫ z, k z) * (∫ x, u x) := by
  calc
    _ = ∫ x, ∫ z, k (z - x) * u x := integral_integral_swap hi
    _ = ∫ x, (∫ z, k z) * u x := by
      apply integral_congr_ae
      filter_upwards with x
      rw [integral_mul_const]
      congr 1
      first
      | exact integral_sub_right_eq_self k x
      | rw [← integral_add_right_eq_self k (-x)]; simp only [sub_eq_add_neg]
      | exact?
    _ = _ := by rw [integral_const_mul]

#check MeasureTheory.integrable_prod_iff
#check MeasureTheory.Integrable.integral_prod_left
#check MeasureTheory.Integrable.integral_prod_right
#check MeasureTheory.integral_sub_right_eq_self
#check MeasureTheory.integral_mul_const
#check MeasureTheory.integral_mono
```
