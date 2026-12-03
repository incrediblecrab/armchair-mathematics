```lean
#check Real.geom_mean_le_arith_mean2_weighted
#check Real.rpow_add
#check Real.rpow_natCast
#check Real.rpow_mul
#check Real.rpow_nonneg
#check Real.sqrt_le_sqrt
#check Real.sq_sqrt
#check real_inner_self_eq_norm_sq
#check real_inner_smul_left
#check real_inner_smul_right
#check norm_add_le
#check norm_smul
#check Finset.exists_max_image
#check Finset.exists_min_image

theorem inverse_snow_chord_identity {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v w : E) (t : ℝ) :
    ‖v - t • w‖ ^ 2 =
      (1 - t) * ‖v‖ ^ 2 + t * ‖v - w‖ ^ 2 - t * (1 - t) * ‖w‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  ring
```
