```lean
namespace Problem
namespace RankTwoRefit

open Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

theorem det_update (M B : Matrix V V ℚ) (hMB : M * B = 1)
    (U : Matrix V (Fin 2) ℚ) (W : Matrix (Fin 2) V ℚ) :
    (M + U * W).det = M.det * (1 + W * (B * U)).det := by
  have he : M * (1 + (B * U) * W) = M + U * W := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hMB, Matrix.one_mul]
  rw [← he, Matrix.det_mul]
  congr 1
  first
  | exact Matrix.det_one_add_mul_comm (B * U) W
  | exact?

theorem numerator_right (M B : Matrix V V ℚ) (hMB : M * B = 1)
    (U : Matrix V (Fin 2) ℚ) (W : Matrix (Fin 2) V ℚ) :
    let S := 1 + W * (B * U)
    let H := S.det • B - (((B * U) * S.adjugate) * W) * B
    (M + U * W) * H = S.det • 1 := by
  let C := B * U
  let S := 1 + W * C
  let N := M + U * W
  change N * (S.det • B - ((C * S.adjugate) * W) * B) = S.det • 1
  have hNB : N * B = 1 + (U * W) * B := by
    rw [N, Matrix.add_mul, hMB]
  have hNC : N * C = U * S := by
    rw [C, ← Matrix.mul_assoc, hNB, Matrix.add_mul, Matrix.one_mul]
    simp only [S, C, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
  calc
    _ = S.det • (N * B) - (((N * C) * S.adjugate) * W) * B := by
      rw [Matrix.mul_sub, Matrix.mul_smul]
      simp only [Matrix.mul_assoc]
    _ = S.det • 1 := by
      rw [hNC, Matrix.mul_assoc U S S.adjugate, Matrix.mul_adjugate,
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul,
        hNB, smul_add, add_sub_cancel_right]

theorem scaled_solution (N H : Matrix V V ℚ) (D : ℚ)
    (hNH : N * H = D • 1) (hD : D ≠ 0) (g : V → ℚ) :
    N *ᵥ (D⁻¹ • (H *ᵥ g)) = g := by
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hNH, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hD, one_smul]

-- Even the zero-cofactor case cannot allow a negative determinant ratio
-- if both inverse matrices are nonnegative. Y and Z here are the scaled
-- endpoint row and column; p and q are the old inverse row and column sums.
theorem ratio_positive (b t k h c p q s w D Y Z : ℚ)
    (hb : 0 ≤ b) (hp : 0 < p) (hq : 0 < q)
    (hD : D = (1-k)*(1-t) + b*(c-h)) (hn : D ≠ 0)
    (hentry : 0 ≤ b / D)
    (hy : Y = (1-k)*p + b*s) (hz : Z = (1-t)*q + b*w)
    (hypos : 0 ≤ Y / D) (hzpos : 0 ≤ Z / D) : 0 < D := by
  by_contra! hle
  have hd : D < 0 := lt_of_le_of_ne hle hn
  have hb0 : b = 0 := by
    by_contra h
    exact (not_lt_of_ge hentry) (div_neg_of_pos_of_neg (lt_of_le_of_ne hb (Ne.symm h)) hd)
  rw [hb0, zero_mul, add_zero] at hD hy hz
  have hy' : Y ≤ 0 := by
    by_contra! h
    exact (not_lt_of_ge hypos) (div_neg_of_pos_of_neg h hd)
  have hz' : Z ≤ 0 := by
    by_contra! h
    exact (not_lt_of_ge hzpos) (div_neg_of_pos_of_neg h hd)
  have hk : 1-k ≤ 0 := by
    by_contra! h
    exact (not_lt_of_ge hy') (hy ▸ mul_pos h hp)
  have ht : 1-t ≤ 0 := by
    by_contra! h
    exact (not_lt_of_ge hz') (hz ▸ mul_pos h hq)
  exact (not_lt_of_ge (hD ▸ mul_nonneg_of_nonpos_of_nonpos hk ht)) hd

end RankTwoRefit
end Problem
```
