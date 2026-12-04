```lean
theorem split_diag_rank_one_field {n K : Type} [Fintype n] [DecidableEq n] [Field K]
    (d : n → K) (c : K) (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d + Matrix.of (fun _ _ : n => c)).det =
      (∏ i, d i) + c * ∑ i, ∏ j ∈ Finset.univ.erase i, d j := by
  classical
  let u := fun i => c / d i
  let v := fun _ : n => (1 : K)
  have he : Matrix.diagonal d + Matrix.of (fun _ _ : n => c) =
      Matrix.diagonal d * (1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit v) := by
    rw [Matrix.mul_add, Matrix.mul_one]
    congr 1
    ext i j
    rw [Matrix.diagonal_mul]
    simp [Matrix.mul_apply, u, v] <;> field_simp [hd i]
  rw [he, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp only [dotProduct, u, v, one_mul, mul_add, mul_one, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)]
  field_simp [hd i]

theorem split_diag_rank_one_domain {n R : Type} [Fintype n] [DecidableEq n]
    [CommRing R] [IsDomain R] (d : n → R) (c : R) (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d + Matrix.of (fun _ _ : n => c)).det =
      (∏ i, d i) + c * ∑ i, ∏ j ∈ Finset.univ.erase i, d j := by
  classical
  let f := algebraMap R (FractionRing R)
  have hi : Function.Injective f := IsFractionRing.injective _ _
  let M := Matrix.diagonal d + Matrix.of (fun _ _ : n => c)
  have hm : M.map f = Matrix.diagonal (fun i => f (d i)) +
      Matrix.of (fun _ _ : n => f c) := by
    ext i j
    by_cases h : i = j <;> simp [M, Matrix.diagonal_apply, h]
  have hn (i : n) : f (d i) ≠ 0 := fun h => hd i (hi (h.trans f.map_zero.symm))
  apply hi
  calc
    f M.det = (M.map f).det := RingHom.map_det _ _
    _ = _ := by
      rw [hm, split_diag_rank_one_field _ _ hn]
      simp

theorem split_trace_diagonal_char {n : Type} [Fintype n] [DecidableEq n]
    (a : n → ℝ) (b : ℝ) :
    (Matrix.diagonal (fun i => Polynomial.X - Polynomial.C (a i)) +
      Matrix.of (fun _ _ : n => Polynomial.X - Polynomial.C b)).det =
    ((Polynomial.X - Polynomial.C b) *
      ∏ i, (Polynomial.X - Polynomial.C (a i))).derivative := by
  rw [split_diag_rank_one_domain _ _ (fun i => Polynomial.X_sub_C_ne_zero (a i))]
  simp [Polynomial.derivative_mul, Polynomial.derivative_prod_finset]
```
