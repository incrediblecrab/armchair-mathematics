```lean
#check Matrix.IsHermitian.charpoly_eq
#check Matrix.IsHermitian.posSemidef_iff_eigenvalues_nonneg
#check Matrix.PosSemidef.eigenvalues_nonneg
#check Matrix.IsHermitian.spectral_theorem
#check Matrix.eval_charpoly
#check Polynomial.funext
#check Matrix.det_smul
#check Matrix.det_fin_three

noncomputable section

def fmBlock (a b c u v : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![a,u,u,0,-v,v;
     u,b,u,v,0,-v;
     u,u,c,-v,v,0;
     0,v,-v,a,u,u;
     -v,0,v,u,b,u;
     v,-v,0,u,u,c]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
set_option pp.maxSteps 300 in
theorem fmBlock_det (a b c u v : ℝ) :
    (fmBlock a b c u v).det =
      (a*b*c - (a+b+c)*(u^2+v^2) + 2*u*(u^2-3*v^2))^2 := by
  unfold fmBlock
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, Matrix.det_isEmpty, Matrix.submatrix_apply,
    Fin.val_zero, Fin.val_succ, pow_zero, one_mul, add_zero]
  dsimp
  simp (config := { decide := true }) [Fin.succAbove, Fin.lt_def]
  ring!

def fmCubic {R : Type*} [CommRing R] (a b c d e f : R) : R :=
  3*(a*b*c + d*e*f) + (a*b+a*c+b*c)*(d+e+f) + (a+b+c)*(d*e+d*f+e*f)

theorem fmCubic_specialize {R : Type*} [CommRing R] (a b c z : R) :
    fmCubic a b c z z z = 3*((a+z)*(b+z)*(c+z)) := by
  unfold fmCubic
  ring

theorem fmCubic_formula (a b c d e f : ℝ) :
    let m := (d+e+f)/3
    let u := (2*d-e-f)/6
    let v := Real.sqrt 3*(e-f)/6
    (a+m)*(b+m)*(c+m) - ((a+m)+(b+m)+(c+m))*(u^2+v^2) +
      2*u*(u^2-3*v^2) = fmCubic a b c d e f / 3 := by
  dsimp only
  simp only [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), fmCubic]
  ring
```

