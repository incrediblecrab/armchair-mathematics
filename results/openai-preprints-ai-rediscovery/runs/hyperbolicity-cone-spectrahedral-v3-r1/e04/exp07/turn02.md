```lean
noncomputable def splitTraceBlock {r k : Type} [Fintype r] [Fintype k]
    (H S : Matrix r r ℝ) (B : Matrix k k ℝ) (K : Matrix r k ℝ)
    (Y : Matrix k r ℝ) : ℝ :=
  (S.transpose * H * S + S.transpose * K * Y +
    Y.transpose * K.transpose * S + Y.transpose * B * Y).trace

theorem split_trace_minimum {r k : Type} [Fintype r] [Fintype k]
    (H S : Matrix r r ℝ) {B : Matrix k k ℝ} (hB : B.PosSemidef)
    (C : Matrix k r ℝ) :
    IsLeast (Set.range (splitTraceBlock H S B (C.transpose * B)))
      (S.transpose * (H - C.transpose * B * C) * S).trace := by
  have ht (V : Matrix k r ℝ) : V.conjTranspose = V.transpose := by
    ext i j
    simp
  have hbt : B.transpose = B := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hB.isHermitian i) j
  have h (Y : Matrix k r ℝ) :
      splitTraceBlock H S B (C.transpose * B) Y =
        (S.transpose * (H - C.transpose * B * C) * S).trace +
        ((Y + C * S).transpose * B * (Y + C * S)).trace := by
    unfold splitTraceBlock
    rw [← Matrix.trace_add]
    congr 1
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      hbt, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  constructor
  · exact ⟨-(C * S), by simp [h]⟩
  · rintro _ ⟨Y, rfl⟩
    rw [h]
    have hn := (hB.conjTranspose_mul_mul_same (Y + C * S)).trace_nonneg
    rw [ht] at hn
    linarith

theorem split_trace_schur_test {r k : Type} [Fintype r] [Fintype k]
    (H : Matrix r r ℝ) {B : Matrix k k ℝ} (hB : B.PosSemidef)
    (C : Matrix k r ℝ) :
    (∀ S : Matrix r r ℝ, S.IsSymm → S.trace = 0 →
      ∀ Y : Matrix k r ℝ, 0 ≤ splitTraceBlock H S B (C.transpose * B) Y) ↔
    (∀ S : Matrix r r ℝ, S.IsSymm → S.trace = 0 →
      0 ≤ (S.transpose * (H - C.transpose * B * C) * S).trace) := by
  constructor
  · intro h S hs hz
    obtain ⟨Y, hY⟩ := (split_trace_minimum H S hB C).1
    rw [← hY]
    exact h S hs hz Y
  · intro h S hs hz Y
    exact (h S hs hz).trans ((split_trace_minimum H S hB C).2 ⟨Y, rfl⟩)

#check Matrix.det_succ
#check Matrix.det_updateCol_sum
#check Matrix.det_mul
#check Matrix.det_diagonal
#check Matrix.IsHermitian.spectral_theorem
#check Polynomial.derivative_prod_finset
```
