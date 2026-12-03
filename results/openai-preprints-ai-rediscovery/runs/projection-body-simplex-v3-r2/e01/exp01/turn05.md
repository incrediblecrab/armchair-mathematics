```lean
open scoped BigOperators

theorem bg_gram_expand {n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] [DecidableEq ι] (B : Matrix ι n ℝ) (w : ι → ℝ) :
    (B.transpose * Matrix.diagonal w * B).det =
      ∑ r : n → ι, (∏ i, w (r i) * B (r i) i) * (B.submatrix r id).det := by
  classical
  have hg (i j : n) :
      (B.transpose * Matrix.diagonal w * B) i j =
        ∑ e, (w e * B e j) * B e i := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro e _
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  have hd (r : n → ι) :
      (B.submatrix r id).det =
        ∑ σ : Equiv.Perm n, (↑↑(Equiv.Perm.sign σ) : ℝ) * ∏ i, B (r i) (σ i) := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  calc
    _ = ∑ σ : Equiv.Perm n, (↑↑(Equiv.Perm.sign σ) : ℝ) *
          ∏ i, ∑ e, (w e * B e i) * B e (σ i) := by
            rw [Matrix.det_apply']
            simp_rw [hg]
    _ = ∑ σ : Equiv.Perm n, ∑ r : n → ι, (↑↑(Equiv.Perm.sign σ) : ℝ) *
          ∏ i, (w (r i) * B (r i) i) * B (r i) (σ i) := by
            simp_rw [Fintype.prod_sum, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [hd, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [Finset.prod_mul_distrib]
      ring

theorem bg_gram_squares {n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] [DecidableEq ι] (B : Matrix ι n ℝ) (w : ι → ℝ) :
    ((Fintype.card n).factorial : ℝ) * (B.transpose * Matrix.diagonal w * B).det =
      ∑ r : n → ι, (∏ i, w (r i)) * (B.submatrix r id).det ^ 2 := by
  classical
  let W (r : n → ι) := ∏ i, w (r i)
  let D (r : n → ι) := (B.submatrix r id).det
  let T (r : n → ι) := W r * (∏ i, B (r i) i) * D r
  let g := (B.transpose * Matrix.diagonal w * B).det
  have hg : g = ∑ r, T r := by
    simpa [g, T, W, D, Finset.prod_mul_distrib] using bg_gram_expand B w
  have hr (σ : Equiv.Perm n) :
      g = ∑ r : n → ι, W r *
          ((↑↑(Equiv.Perm.sign σ) : ℝ) * ∏ i, B (r (σ i)) i) * D r := by
    let re : (n → ι) ≃ (n → ι) :=
      { toFun := fun r i => r (σ i)
        invFun := fun r i => r (σ.symm i)
        left_inv := fun r => by funext i; simp
        right_inv := fun r => by funext i; simp }
    rw [hg, ← re.sum_comp T]
    apply Finset.sum_congr rfl
    intro r _
    have hW : W (re r) = W r := σ.prod_comp (fun i => w (r i))
    have hD : D (re r) = (↑↑(Equiv.Perm.sign σ) : ℝ) * D r :=
      Matrix.det_permute σ (B.submatrix r id)
    change W (re r) * (∏ i, B (r (σ i)) i) * D (re r) = _
    rw [hW, hD]
    ring
  have hd (r : n → ι) : D r =
      ∑ σ : Equiv.Perm n, (↑↑(Equiv.Perm.sign σ) : ℝ) * ∏ i, B (r (σ i)) i :=
    Matrix.det_apply' (B.submatrix r id)
  change ((Fintype.card n).factorial : ℝ) * g = ∑ r, W r * D r ^ 2
  calc
    _ = ∑ _σ : Equiv.Perm n, g := by simp [Fintype.card_perm, nsmul_eq_mul]
    _ = ∑ σ : Equiv.Perm n, ∑ r : n → ι, W r *
          ((↑↑(Equiv.Perm.sign σ) : ℝ) * ∏ i, B (r (σ i)) i) * D r :=
        Finset.sum_congr rfl fun σ _ => hr σ
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← hd]
      ring

theorem bg_gram_abs {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι (Fin d) ℝ) (w : ι → ℝ)
    (hm : ∀ r : Fin d → ι, (B.submatrix r id).det = 0 ∨ |(B.submatrix r id).det| = 1) :
    (d.factorial : ℝ) * (B.transpose * Matrix.diagonal w * B).det =
      ∑ r : Fin d → ι, (∏ i, w (r i)) * |(B.submatrix r id).det| := by
  rw [← Fintype.card_fin d, bg_gram_squares]
  apply Finset.sum_congr rfl
  intro r _
  rcases hm r with hz | ho
  · simp [hz]
  · rw [← sq_abs, ho, one_pow]
```
