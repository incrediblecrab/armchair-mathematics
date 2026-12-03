```lean
private def paraCorr (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, a, b; a, 1, c; b, c, 1]

private theorem para_cofactor_identity (a b c : ℝ) :
    (4 : ℝ) • (paraCorr (-a/2) (-b/2) (-c/2)).adjugate =
      (3 : ℝ) • paraCorr a b c + (paraCorr a b c).adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [paraCorr, Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_two,
      Matrix.submatrix, Fin.succAbove, Matrix.smul_apply, Matrix.add_apply] <;> ring

#check Matrix.adjugate_fin_three
#check Matrix.PosDef
#check Matrix.PosDef.adjugate
#check Matrix.PosSemidef.adjugate
#check Matrix.PosDef.add_posSemidef
#check Matrix.PosSemidef.diagonal
#check Matrix.posDef_iff_dotProduct_mulVec
#check Matrix.posSemidef_iff_dotProduct_mulVec
#check Matrix.PosDef.det_pos
#check Matrix.PosDef.submatrix
#check Matrix.mul_adjugate
#check Matrix.dotProduct_mulVec
```
