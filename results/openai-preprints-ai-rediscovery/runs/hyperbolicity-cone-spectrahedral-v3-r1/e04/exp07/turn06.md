```lean
noncomputable def splitTraceBlock {r k : Type} [Fintype r] [Fintype k]
    (H S : Matrix r r ℝ) (B : Matrix k k ℝ) (K : Matrix r k ℝ)
    (Y : Matrix k r ℝ) : ℝ :=
  (S.transpose * H * S + S.transpose * K * Y +
    Y.transpose * K.transpose * S + Y.transpose * B * Y).trace

theorem split_gram_trace_nonneg {a b : Type} [Fintype a] [Fintype b]
    (V : Matrix a b ℝ) : 0 ≤ (V.transpose * V).trace := by
  classical
  have ht : V.conjTranspose = V.transpose := by ext i j; simp
  simpa only [ht, Matrix.mul_one] using
    ((Matrix.PosSemidef.one : (1 : Matrix a a ℝ).PosSemidef).conjTranspose_mul_mul_same V).trace_nonneg

theorem split_trace_shift {r k : Type} [Fintype r] [Fintype k]
    [DecidableEq r] [DecidableEq k] (H S : Matrix r r ℝ) (B : Matrix k k ℝ)
    (K : Matrix r k ℝ) (Y : Matrix k r ℝ) (δ : ℝ) :
    splitTraceBlock (H + δ • 1) S (B + δ • 1) K Y =
      splitTraceBlock H S B K Y + δ * ((S.transpose * S).trace + (Y.transpose * Y).trace) := by
  simp only [splitTraceBlock, Matrix.mul_add, Matrix.add_mul, mul_smul_comm,
    smul_mul_assoc, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

theorem split_trace_regularize {r k : Type} [Fintype r] [Fintype k]
    [DecidableEq r] [DecidableEq k] (H : Matrix r r ℝ) (B : Matrix k k ℝ)
    (K : Matrix r k ℝ) :
    (∀ S : Matrix r r ℝ, S.IsSymm → S.trace = 0 →
      ∀ Y : Matrix k r ℝ, 0 ≤ splitTraceBlock H S B K Y) ↔
    (∀ δ : ℝ, 0 < δ → ∀ S : Matrix r r ℝ, S.IsSymm → S.trace = 0 →
      ∀ Y : Matrix k r ℝ, 0 ≤ splitTraceBlock (H + δ • 1) S (B + δ • 1) K Y) := by
  constructor
  · intro h δ hδ S hs hz Y
    rw [split_trace_shift]
    exact add_nonneg (h S hs hz Y) (mul_nonneg hδ.le
      (add_nonneg (split_gram_trace_nonneg S) (split_gram_trace_nonneg Y)))
  · intro h S hs hz Y
    let q := splitTraceBlock H S B K Y
    let g := (S.transpose * S).trace + (Y.transpose * Y).trace
    have hg : 0 ≤ g := add_nonneg (split_gram_trace_nonneg S) (split_gram_trace_nonneg Y)
    change 0 ≤ q
    by_contra! hq
    have hd : 0 < -q / (g + 1) := div_pos (neg_pos.mpr hq) (by linarith)
    have hh := h _ hd S hs hz Y
    rw [split_trace_shift] at hh
    change 0 ≤ q + -q / (g + 1) * g at hh
    have hm := mul_nonneg hh (show 0 ≤ g + 1 by linarith)
    rw [add_mul, mul_right_comm (-q / (g + 1)) g, div_mul_cancel₀ _ (by linarith)] at hm
    linarith

#check Matrix.PosDef.det_pos
#check Matrix.PosDef.smul
#check Matrix.PosSemidef.add_posDef
#check Matrix.PosDef.add_posSemidef
#check Matrix.mul_nonsing_inv
#check Matrix.nonsing_inv_mul
```
