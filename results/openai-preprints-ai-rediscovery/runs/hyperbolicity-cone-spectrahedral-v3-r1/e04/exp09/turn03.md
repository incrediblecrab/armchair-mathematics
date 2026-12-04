```lean
#check Matrix.det_succ_row_zero
#check Matrix.det_fin_three
#check Matrix.eval_charpoly
#check Matrix.IsHermitian.charpoly_eq
#check Matrix.IsHermitian.eigenvalues
#check Matrix.IsHermitian.posSemidef_iff_eigenvalues_nonneg
#check Matrix.posSemidef_iff_eigenvalues_nonneg
#check Matrix.IsHermitian.spectral_theorem
#check Matrix.PosSemidef.eigenvalues_nonneg
#check Polynomial.eval_prod
#check Polynomial.aeval_prod
#check MvPolynomial.eval₂Hom_C
#check MvPolynomial.eval₂Hom_X
#check Polynomial.funext
#check Matrix.isHermitian_iff_isSymm

def fmBlock (a b c u v : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![a,u,u,0,-v,v;
     u,b,u,v,0,-v;
     u,u,c,-v,v,0;
     0,v,-v,a,u,u;
     -v,0,v,u,b,u;
     v,-v,0,u,u,c]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem fmBlock_det (a b c u v : ℝ) :
    (fmBlock a b c u v).det =
      (a*b*c - (a+b+c)*(u^2+v^2) + 2*u*(u^2-3*v^2))^2 := by
  unfold fmBlock
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, Matrix.det_isEmpty, Matrix.submatrix_apply,
    Fin.val_zero, Fin.val_succ, pow_zero, one_mul, add_zero]
  dsimp
  ring
```
