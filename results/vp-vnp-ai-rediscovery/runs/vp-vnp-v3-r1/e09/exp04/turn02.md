```lean
#check Matrix.fromCols_mul_fromRows
#check Matrix.fromCols
#check Matrix.fromRows
#check Matrix.submatrix_mul
#check Matrix.mul_submatrix
#check Matrix.submatrix_mul_equiv
#check Matrix.mul_apply
#check Matrix.smul_mul
#check Matrix.smul_mul_assoc
#check Matrix.kronecker_zero
#check Matrix.zero_kronecker
#check Matrix.kroneckerMap_zero_left
#check Matrix.kroneckerMap_zero_right
#check Matrix.rank_zero
#check Matrix.one_apply
#check Matrix.one_apply_eq
#check Matrix.one_apply_ne
#check Finset.mul_sum
#check Fintype.card_sum

private theorem k4_rank_factor {I J K F : Type} [Fintype J] [Fintype K] [Field F]
    (L : Matrix I K F) (R : Matrix K J F) :
    (L * R).rank ≤ Fintype.card K :=
  (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)

private theorem k4_rank_two_factors {I J K H F : Type}
    [Fintype J] [Fintype K] [Fintype H] [Field F]
    (L : Matrix I K F) (R : Matrix K J F)
    (S : Matrix I H F) (T : Matrix H J F) :
    (L * R + S * T).rank ≤ Fintype.card K + Fintype.card H := by
  classical
  simpa only [Matrix.fromCols_mul_fromRows, Fintype.card_sum] using
    k4_rank_factor (Matrix.fromCols L S) (Matrix.fromRows R T)
```
