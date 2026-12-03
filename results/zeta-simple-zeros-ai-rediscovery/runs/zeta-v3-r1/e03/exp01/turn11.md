```lean
-- Imaginary part of the positively oriented boundary integral.
noncomputable def rectArgFlux (F : ℂ → ℂ) (l r b t : ℝ) : ℝ :=
  ((∫ x in l..r, (F ((x : ℂ) + (b : ℂ) * Complex.I)).im) -
   (∫ x in l..r, (F ((x : ℂ) + (t : ℂ) * Complex.I)).im)) +
  ((∫ y in b..t, (F ((r : ℂ) + (y : ℂ) * Complex.I)).re) -
   (∫ y in b..t, (F ((l : ℂ) + (y : ℂ) * Complex.I)).re))

-- The same primitive works for both vertical and horizontal edges,
-- including the signs on the top and left edges.
theorem rect_kernel_integral (a b c d : ℝ) (hd : d ≠ 0) :
    (∫ x in a..b, d / ((x - c)^2 + d^2)) =
      Real.arctan ((b - c) / d) - Real.arctan ((a - c) / d) := by
  have hn (x : ℝ) : (x - c)^2 + d^2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hd)).ne'
  have H (x : ℝ) : HasDerivAt (fun y : ℝ => Real.arctan ((y - c) / d))
      (d / ((x - c)^2 + d^2)) x := by
    convert (Real.hasDerivAt_arctan ((x - c) / d)).comp x
      (((hasDerivAt_id x).sub_const c).div_const d) using 1
    field_simp [hd, hn x] <;> ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => H x)
    ((continuous_const.div (by fun_prop) hn).intervalIntegrable _ _)

#check Real.arctan_inv_of_pos
#check Real.arctan_add_arctan_inv_of_pos
#check ContinuousLinearMap.intervalIntegral_comp_comm
#check Complex.imCLM_apply
#check Complex.integral_im
#check intervalIntegral.integral_neg
#check Complex.inv_re
#check Complex.inv_im
#check Complex.sq_norm
#check Complex.normSq_apply
```
