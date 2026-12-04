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
    simp [Matrix.diagonal_mul, Matrix.mul_apply, u, v, hd i, mul_div_cancel₀,
      mul_comm (d i)]
  rw [he, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp only [dotProduct, u, v, one_mul, mul_add, mul_one, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)]
  field_simp [hd i]

#check Matrix.diagonal_mul
#check Finset.mul_prod_erase
#check IsFractionRing.injective
#check Polynomial.X_sub_C_ne_zero
#check Matrix.PosSemidef.diagonal
#check Matrix.isHermitian_diagonal
```
