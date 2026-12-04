```lean
theorem dyadic_geometric_majorant {B C δ σ R t : ℝ} (j : ℕ)
    (hC : 0 ≤ C) (hδ : 0 < δ) (hσ : 1 / 2 + δ ≤ σ)
    (ht : 0 ≤ t) (htR : t ≤ R)
    (hB : B ≤ C ^ 2 * ((2 : ℝ) ^ j) ^ (2 + δ)) :
    t * ((2 : ℝ) ^ j) ^ (-σ - 1) * Real.sqrt ((2 : ℝ) ^ j * B) ≤
      R * C * ((2 : ℝ) ^ (-δ / 2)) ^ j := by
  let X : ℝ := 2 ^ j
  have hX : 0 < X := by positivity
  have hX1 : 1 ≤ X := one_le_pow₀ (by norm_num)
  change B ≤ C ^ 2 * X ^ (2 + δ) at hB
  have hsqrt : Real.sqrt (X * B) ≤ C * X ^ ((3 + δ) / 2) := by
    apply (Real.sqrt_le_iff).2
    refine ⟨mul_nonneg hC (Real.rpow_nonneg hX.le _), ?_⟩
    calc
      X * B ≤ X * (C ^ 2 * X ^ (2 + δ)) := mul_le_mul_of_nonneg_left hB hX.le
      _ = C ^ 2 * (X ^ (1 : ℝ) * X ^ (2 + δ)) := by rw [Real.rpow_one]; ring
      _ = (C * X ^ ((3 + δ) / 2)) ^ 2 := by
        rw [mul_pow, ← Real.rpow_add hX, ← Real.rpow_natCast_mul hX.le]
        congr 2 <;> push_cast <;> ring
  have he : X ^ ((-σ - 1) + (3 + δ) / 2) ≤ X ^ (-δ / 2) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have heq : X ^ (-δ / 2) = ((2 : ℝ) ^ (-δ / 2)) ^ j := by
    dsimp [X]
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [mul_comm (j : ℝ)]
  change t * X ^ (-σ - 1) * _ ≤ _
  calc
    _ ≤ t * X ^ (-σ - 1) * (C * X ^ ((3 + δ) / 2)) :=
      mul_le_mul_of_nonneg_left hsqrt (mul_nonneg ht (Real.rpow_nonneg hX.le _))
    _ = (t * C) * X ^ ((-σ - 1) + (3 + δ) / 2) := by rw [Real.rpow_add hX]; ring
    _ ≤ (R * C) * X ^ (-δ / 2) := mul_le_mul (mul_le_mul_of_nonneg_right htR hC)
      he (Real.rpow_nonneg hX.le _) (mul_nonneg (ht.trans htR) hC)
    _ = _ := by rw [heq]

#check Real.rpow_natCast_mul
#check Real.rpow_natCast
#check Real.sqrt_le_iff
#check Real.rpow_lt_one_of_one_lt_of_neg
#check differentiableOn_tsum_of_summable_norm
#check Complex.differentiableOn_tsum_of_summable_norm
#check HasSumLocallyUniformlyOn.differentiableOn
#check HasSumLocallyUniformlyOn.of_norm_le
#check Summable.hasSumUniformlyOn_of_norm_le
#find IsPreconnected (_ \ {_})
#find LSeries _ _ = (riemannZeta _)⁻¹
#find LSeries _ _ * riemannZeta _ = 1
#find LSeries _ _ = riemannZeta _
#find LSeries _ _ * LSeries _ _ = 1
#find DifferentiableAt ℂ Complex.Gammaℝ _
#find DifferentiableOn ℂ (fun z => ∑' n : ℕ, _ n z) _
```
