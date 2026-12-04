```lean
theorem split_det_product_slope (m z w : ℝ) (f : Polynomial ℝ) :
    (((Polynomial.C (w-z) + Polynomial.C m * Polynomial.X) * f).derivative).eval 0 =
      m * f.eval 0 + (w-z) * f.derivative.eval 0 := by
  simp [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.eval_add,
    Polynomial.eval_mul, add_comm]

theorem split_schur_square {r k : Type} [Fintype r] [Fintype k]
    (H S : Matrix r r ℝ) (B : Matrix k k ℝ) (C Y : Matrix k r ℝ) :
    S.transpose * H * S + S.transpose * (C.transpose * B) * Y +
        Y.transpose * (B * C) * S + Y.transpose * B * Y =
      S.transpose * (H - C.transpose * B * C) * S +
        (Y + C * S).transpose * B * (Y + C * S) := by
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

#check Matrix.PosSemidef.conjTranspose_mul_mul_same
#check Matrix.PosSemidef.trace_nonneg
#check Matrix.PosSemidef.diag_nonneg
#check Matrix.PosSemidef.dotProduct_mulVec_nonneg
#check Matrix.PosDef
#check Matrix.det_fin_one
#check Polynomial.derivative_prod
```
