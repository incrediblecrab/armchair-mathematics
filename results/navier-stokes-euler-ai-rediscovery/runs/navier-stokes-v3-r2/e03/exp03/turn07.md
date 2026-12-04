```lean
private theorem strain_cutoff_gradient {η g : V → ℝ} {x : V}
    (hη : DifferentiableAt ℝ η x) (hg : DifferentiableAt ℝ g x) :
    ‖fderiv ℝ (fun y => η y * g y) x‖ ^ 2 ≤
      2 * (η x ^ 2 * ‖fderiv ℝ g x‖ ^ 2 + ‖fderiv ℝ η x‖ ^ 2 * g x ^ 2) := by
  let a := |η x| * ‖fderiv ℝ g x‖
  let b := |g x| * ‖fderiv ℝ η x‖
  have hn : ‖fderiv ℝ (fun y => η y * g y) x‖ ≤ a + b := by
    rw [(hη.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
    calc
      _ ≤ _ := norm_add_le _ _
      _ = a + b := by simp [a, b, norm_smul, Real.norm_eq_abs, add_comm]
  calc
    _ ≤ (a + b) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith only [sq_nonneg (a - b)]
    _ = _ := by simp only [a, b, mul_pow, sq_abs]; ring

#find eLpNorm _ _ _ ≤ _ * eLpNorm (fderiv _ _) _ _
#find (∫ x, _ x * _ x ∂_) ≤ _ * _
#check MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
#check MeasureTheory.eLpNorm_mul_le
#check MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq
```
