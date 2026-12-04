```lean
theorem cliff_rank_update {n k : Type} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] {𝕜 : Type} [Field 𝕜]
    (M T : Matrix n n 𝕜) (U : Matrix n k 𝕜) (a c : 𝕜)
    (hT : M * T = 1) (hc : U.transpose * T * U = c • 1) :
    (M + a • (U * U.transpose)).det = M.det * (1 + a * c) ^ Fintype.card k := by
  classical
  have hf : M + a • (U * U.transpose) = M * (1 + (a • (T * U)) * U.transpose) := by
    simp [Matrix.mul_add, Matrix.smul_mul, ← Matrix.mul_assoc, hT]
  rw [hf, Matrix.det_mul, Matrix.det_one_add_mul_comm, Matrix.mul_smul,
    ← Matrix.mul_assoc, hc, smul_smul]
  have hs : (1 : Matrix k k 𝕜) + (a * c) • 1 = (1 + a * c) • 1 := by
    rw [add_smul, one_smul]
  simp [hs]

theorem cliff_det_on_units {n k : Type} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] (U : Matrix (n × k) k ℝ)
    (hc : ∀ B : Matrix n n ℝ, B.IsSymm →
      U.transpose * Matrix.kroneckerMap (· * ·) B (1 : Matrix k k ℝ) * U = B.trace • 1)
    (L : Matrix n n ℝ) (hL : L.IsSymm) (hn : L.det ≠ 0) (a : ℝ) :
    (Matrix.kroneckerMap (· * ·) L (1 : Matrix k k ℝ) + a • (U * U.transpose)).det =
      (L.det + a * L.adjugate.trace) ^ Fintype.card k := by
  let B := L.det⁻¹ • L.adjugate
  have hB : B.IsSymm := by
    change (L.det⁻¹ • L.adjugate).transpose = _
    rw [Matrix.transpose_smul]
    congr 1
    first
    | rw [← Matrix.adjugate_transpose, hL]
    | rw [Matrix.adjugate_transpose, hL]
  have hi : L * B = 1 := by
    simp [B, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hn]
  have hT : Matrix.kroneckerMap (· * ·) L (1 : Matrix k k ℝ) *
      Matrix.kroneckerMap (· * ·) B (1 : Matrix k k ℝ) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hi, one_mul, Matrix.one_kronecker_one]
  rw [cliff_rank_update _ _ U a _ hT (hc B hB), Matrix.det_kronecker,
    Matrix.det_one, one_pow, mul_one, ← mul_pow]
  congr 1
  simp only [B, Matrix.trace_smul, smul_eq_mul]
  field_simp [hn] <;> ring

#check Matrix.eval_charpoly
#check Matrix.charpoly_monic
#check Polynomial.finite_setOf_isRoot
#check Set.Finite.dense_compl
#check Continuous.ext_on
#check Set.EqOn.closure
#check Matrix.continuous_det
#check Matrix.adjugate_apply
#check Matrix.adjugate_fin_three
#check Matrix.adjugate_transpose
#check Matrix.scalar_apply
#check Matrix.smul_eq_diagonal_mul
```
