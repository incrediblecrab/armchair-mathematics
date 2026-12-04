```lean
theorem split_schur_det_factor {r k R : Type} [Fintype r] [Fintype k]
    [DecidableEq r] [DecidableEq k] [CommRing R]
    (H : Matrix r r R) (B : Matrix k k R) (U : Matrix r k R) (V : Matrix k r R) :
    (Matrix.fromBlocks H (U * B) (B * V) B).det =
      (H - U * B * V).det * B.det := by
  have he : Matrix.fromBlocks H (U * B) (B * V) B =
      Matrix.fromBlocks (1 : Matrix r r R) U 0 (1 : Matrix k k R) *
        Matrix.fromBlocks (H - U * B * V) 0 (B * V) B := by
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.mul_assoc]
  rw [he, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂]
  simp

theorem split_schur_derivative {r k : Type} [Fintype r] [Fintype k]
    [DecidableEq r] [DecidableEq k] (H : Matrix r r (Polynomial ℝ))
    (B : Matrix k k ℝ) (U : Matrix r k (Polynomial ℝ)) (V : Matrix k r (Polynomial ℝ)) :
    let B' := B.map (Polynomial.C : ℝ →+* Polynomial ℝ)
    (Matrix.fromBlocks H (U * B') (B' * V) B').det.derivative =
      (H - U * B' * V).det.derivative * Polynomial.C B.det := by
  dsimp only
  rw [split_schur_det_factor]
  have hb : (B.map (Polynomial.C : ℝ →+* Polynomial ℝ)).det = Polynomial.C B.det := by
    exact (RingHom.map_det _ _).symm
  rw [hb, Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero]

#check Matrix.det_succ_row_zero
#check Matrix.det_updateCol_add
#check Matrix.det_one_add_replicateCol_mul_replicateRow
#check Matrix.det_smul
#check Matrix.det_fromBlocks_one₂₂
```
