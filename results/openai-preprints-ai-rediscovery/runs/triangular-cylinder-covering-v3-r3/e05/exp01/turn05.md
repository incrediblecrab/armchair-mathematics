```lean
noncomputable def sheetMap (a b c d : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  ((a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ).prod
   (c • LinearMap.fst ℝ ℝ ℝ + d • LinearMap.snd ℝ ℝ ℝ))

lemma sheetMap_apply (a b c d x t : ℝ) :
    sheetMap a b c d (x,t) = (a*x+b*t,c*x+d*t) := rfl

lemma sheetMap_det (a b c d : ℝ) :
    LinearMap.det (sheetMap a b c d) = a*d-b*c := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  rfl

-- The sheet w = e*s + f*x retains the full narrower slice width for
-- either sign of e,f. Choose its signs to maximize the third Jacobian.
lemma sheet_best_signs (k l : ℝ) :
    ∃ e f : ℝ, |e| = 1 ∧ |f| = 1 ∧ |l-f-e*k| = 1+|k|+|l| := by
  rcases le_total 0 k with hk | hk <;> rcases le_total 0 l with hl | hl
  · refine ⟨-1,-1,by norm_num,by norm_num,?_⟩
    rw [abs_of_nonneg hk, abs_of_nonneg hl, abs_of_nonneg (by linarith : 0 ≤ l-(-1)-(-1)*k)]
    ring
  · refine ⟨1,1,by norm_num,by norm_num,?_⟩
    rw [abs_of_nonneg hk, abs_of_nonpos hl, abs_of_nonpos (by linarith : l-1-1*k ≤ 0)]
    ring
  · refine ⟨1,-1,by norm_num,by norm_num,?_⟩
    rw [abs_of_nonpos hk, abs_of_nonneg hl, abs_of_nonneg (by linarith : 0 ≤ l-(-1)-1*k)]
    ring
  · refine ⟨-1,1,by norm_num,by norm_num,?_⟩
    rw [abs_of_nonpos hk, abs_of_nonpos hl, abs_of_nonpos (by linarith : l-1-(-1)*k ≤ 0)]
    ring

lemma sheet_jacobian_dominates (k l : ℝ) :
    Real.sqrt (1/2+k^2+l^2) < 1+|k|+|l| := by
  have H := Real.sq_sqrt (show 0 ≤ 1/2+k^2+l^2 by positivity)
  have hk := abs_nonneg k
  have hl := abs_nonneg l
  nlinarith [sq_abs k, sq_abs l, mul_nonneg hk hl,
    Real.sqrt_nonneg (1/2+k^2+l^2),
    sq_nonneg (Real.sqrt (1/2+k^2+l^2) - (1+|k|+|l|))]
```
