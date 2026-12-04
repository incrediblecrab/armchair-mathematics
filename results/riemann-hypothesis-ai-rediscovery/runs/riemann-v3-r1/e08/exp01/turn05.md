```lean
theorem nmShell_projection_of_pivots {X : Type*} {h : ℕ}
    (K : X → X → ℝ) (s : Fin h → X) (f : Fin h → X → ℝ)
    (w : Fin h → ℝ) (d : X → ℝ)
    (hsym : ∀ m n, K m n = K n m)
    (hfac : ∀ m n, K m n = (∑ k, w k * f k m * f k n) + d m * d n * K m n)
    (hd : ∀ i, d (s i) = 0)
    (htri : ∀ i j : Fin h, j < i → f i (s j) = 0)
    (hdiag : ∀ i, f i (s i) ≠ 0) (hw : ∀ i, w i ≠ 0) :
    let A : Matrix (Fin h) (Fin h) ℝ := fun i j => K (s i) (s j)
    let B : Matrix (Fin h) X ℝ := fun i n => K (s i) n
    IsUnit A.det ∧ B.transpose * A⁻¹ * B =
      (fun m n => K m n - d m * d n * K m n : Matrix X X ℝ) := by
  classical
  let A : Matrix (Fin h) (Fin h) ℝ := fun i j => K (s i) (s j)
  let B : Matrix (Fin h) X ℝ := fun i n => K (s i) n
  let U : Matrix (Fin h) (Fin h) ℝ := fun i j => w i * f i (s j)
  let V : Matrix (Fin h) (Fin h) ℝ := fun i j => f i (s j)
  let L : Matrix (Fin h) X ℝ := fun i n => w i * f i n
  let F : Matrix (Fin h) X ℝ := f
  change IsUnit A.det ∧ B.transpose * A⁻¹ * B = _
  have unit_tri (T : Matrix (Fin h) (Fin h) ℝ)
      (hz : ∀ i j : Fin h, j < i → T i j = 0) (hn : ∀ i, T i i ≠ 0) :
      IsUnit T.det := by
    have he : T.det = ∏ i, T i i := by
      apply Matrix.det_of_upperTriangular
      intro i j hij
      exact hz i j hij
    rw [he, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)
  have hU : IsUnit U.det := unit_tri U
    (fun i j hij => by simp [U, htri i j hij])
    (fun i => mul_ne_zero (hw i) (hdiag i))
  have hV : IsUnit V.det := unit_tri V htri hdiag
  have hA : U.transpose * V = A := by
    ext i j
    change (∑ k, w k * f k (s i) * f k (s j)) = K (s i) (s j)
    simpa only [hd, zero_mul, add_zero] using (hfac (s i) (s j)).symm
  have hB : U.transpose * F = B := by
    ext i n
    change (∑ k, w k * f k (s i) * f k n) = K (s i) n
    simpa only [hd, zero_mul, add_zero] using (hfac (s i) n).symm
  have hBt : L.transpose * V = B.transpose := by
    ext m i
    change (∑ k, w k * f k m * f k (s i)) = K (s i) m
    rw [hsym (s i) m]
    simpa only [hd, mul_zero, zero_mul, add_zero] using (hfac m (s i)).symm
  have hUV : IsUnit (U.transpose * V).det := by
    simpa only [Matrix.det_mul, Matrix.det_transpose] using hU.mul hV
  have hcancel : (U.transpose * V)⁻¹ * U.transpose = V⁻¹ := by
    calc
      _ = ((U.transpose * V)⁻¹ * U.transpose) * (V * V⁻¹) := by
        rw [Matrix.mul_nonsing_inv V hV, Matrix.mul_one]
      _ = ((U.transpose * V)⁻¹ * (U.transpose * V)) * V⁻¹ := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul _ hUV, Matrix.one_mul]
  refine ⟨hA ▸ hUV, ?_⟩
  calc
    B.transpose * A⁻¹ * B =
        (L.transpose * V) * (U.transpose * V)⁻¹ * (U.transpose * F) := by rw [hBt, hA, hB]
    _ = L.transpose * (V * (((U.transpose * V)⁻¹ * U.transpose) * F)) := by
      simp only [Matrix.mul_assoc]
    _ = L.transpose * F := by
      rw [hcancel, ← Matrix.mul_assoc V V⁻¹ F, Matrix.mul_nonsing_inv V hV, Matrix.one_mul]
    _ = _ := by
      ext m n
      change (∑ k, w k * f k m * f k n) = K m n - d m * d n * K m n
      exact eq_sub_of_add_eq (hfac m n).symm
```
