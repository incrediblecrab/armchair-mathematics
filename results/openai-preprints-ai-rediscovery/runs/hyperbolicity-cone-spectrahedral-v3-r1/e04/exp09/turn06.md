```lean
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
  simp (config := { decide := true }) [Fin.succAbove]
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

def fmPencil (x : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let m := (x 3 + x 4 + x 5)/3
  fmBlock (x 0+m) (x 1+m) (x 2+m) ((2*x 3-x 4-x 5)/6) (Real.sqrt 3*(x 4-x 5)/6)

def fmCoeff (i : Fin 6) := fmPencil (fun j => if j = i then 1 else 0)

def fmQ (x : Fin 6 → ℝ) := fmCubic (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) / 3

theorem fmPencil_det (x : Fin 6 → ℝ) : (fmPencil x).det = fmQ x ^ 2 :=
  (fmBlock_det ..).trans (congrArg (fun r : ℝ => r^2)
    (fmCubic_formula (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)))

theorem fmPencil_symm (x : Fin 6 → ℝ) : (fmPencil x).IsSymm := by
  change (fmPencil x).transpose = fmPencil x
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

set_option maxHeartbeats 3000000 in
theorem fmPencil_sum (x : Fin 6 → ℝ) : (∑ i, x i • fmCoeff i) = fmPencil x := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;> norm_num [fmCoeff, fmPencil, fmBlock, Fin.ext_iff] <;> ring

set_option maxHeartbeats 3000000 in
theorem fmPencil_line (x : Fin 6 → ℝ) (t : ℝ) :
    fmPencil (fun i => t/2 - x i) = Matrix.scalar (Fin 6) t - fmPencil x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fmPencil, fmBlock, Matrix.sub_apply, Matrix.scalar, Matrix.diagonal, Fin.ext_iff] <;>
    ring

def fmPoly : MvPolynomial (Fin 6) ℝ :=
  MvPolynomial.C (1/3 : ℝ) *
    fmCubic (.X 0) (.X 1) (.X 2) (.X 3) (.X 4) (.X 5)

theorem fmLineEval (x : Fin 6 → ℝ) (t : ℝ) :
    Polynomial.eval t (linePolynomial fmPoly (fun _ => 1/2) x) =
      fmQ (fun i => t/2 - x i) := by
  let g : MvPolynomial (Fin 6) ℝ →+* ℝ := (Polynomial.evalRingHom t).comp
    (MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (1/2 : ℝ) * Polynomial.X -
        Polynomial.C (x i)))
  change g fmPoly = _
  simp only [fmPoly, fmQ, fmCubic, map_mul, map_add, map_ofNat]
  simp [g] <;> ring

theorem fmCharpoly (x : Fin 6 → ℝ) :
    (fmPencil x).charpoly = linePolynomial fmPoly (fun _ => 1/2) x ^ 2 := by
  apply Polynomial.funext
  intro t
  rw [Matrix.eval_charpoly, ← fmPencil_line, fmPencil_det, Polynomial.eval_pow, fmLineEval]

theorem fmHerm (x : Fin 6 → ℝ) : (fmPencil x).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (fmPencil_symm x)

theorem fmRoot_iff (x : Fin 6 → ℝ) (t : ℂ) :
    Polynomial.aeval t (linePolynomial fmPoly (fun _ => 1/2) x) = 0 ↔
      ∃ i : Fin 6, t = ((fmHerm x).eigenvalues i : ℂ) := by
  calc
    _ ↔ Polynomial.aeval t (linePolynomial fmPoly (fun _ => 1/2) x ^ 2) = 0 := by simp
    _ ↔ Polynomial.aeval t (fmPencil x).charpoly = 0 := by rw [fmCharpoly]
    _ ↔ _ := by
      rw [(fmHerm x).charpoly_eq]
      simp [map_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

theorem fmPoly_homogeneous : fmPoly.IsHomogeneous 3 := by
  let X : Fin 6 → MvPolynomial (Fin 6) ℝ := MvPolynomial.X
  have hx (i : Fin 6) : (X i).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℝ i
  have h1 (i j k : Fin 6) : (X i + X j + X k).IsHomogeneous 1 :=
    ((hx i).add (hx j)).add (hx k)
  have h2 (i j k : Fin 6) : (X i * X j + X i * X k + X j * X k).IsHomogeneous 2 :=
    (((hx i).mul (hx j)).add ((hx i).mul (hx k))).add ((hx j).mul (hx k))
  have h3 (i j k : Fin 6) : (X i * X j * X k).IsHomogeneous 3 :=
    ((hx i).mul (hx j)).mul (hx k)
  have hc : (3 : MvPolynomial (Fin 6) ℝ).IsHomogeneous 0 := by
    simpa only [map_ofNat] using MvPolynomial.isHomogeneous_C (Fin 6) (3 : ℝ)
  exact (MvPolynomial.isHomogeneous_C (Fin 6) (1/3 : ℝ)).mul
    (((hc.mul ((h3 0 1 2).add (h3 3 4 5))).add ((h2 0 1 2).mul (h1 3 4 5))).add
      ((h1 0 1 2).mul (h2 3 4 5)))

theorem fmHyperbolic : IsHyperbolic fmPoly (fun _ => 1/2) := by
  refine ⟨⟨3, fmPoly_homogeneous⟩, ?_, ?_⟩
  · norm_num [fmPoly, fmCubic]
  · intro x t ht
    obtain ⟨i, rfl⟩ := (fmRoot_iff x t).mp ht
    rfl

theorem fmCone : IsSpectrahedral (hyperbolicityCone fmPoly (fun _ => 1/2)) := by
  refine ⟨6, by decide, fmCoeff, fun i => fmPencil_symm _, ?_⟩
  apply Set.ext
  intro x
  change (∀ t : ℂ, Polynomial.aeval t (linePolynomial fmPoly (fun _ => 1/2) x) = 0 →
    t.im = 0 ∧ 0 ≤ t.re) ↔ (∑ i, x i • fmCoeff i).PosSemidef
  rw [fmPencil_sum, (fmHerm x).posSemidef_iff_eigenvalues_nonneg]
  constructor
  · intro h i
    exact (h _ ((fmRoot_iff x _).mpr ⟨i, rfl⟩)).2
  · intro h t ht
    obtain ⟨i, rfl⟩ := (fmRoot_iff x t).mp ht
    exact ⟨rfl, h i⟩

end
```
