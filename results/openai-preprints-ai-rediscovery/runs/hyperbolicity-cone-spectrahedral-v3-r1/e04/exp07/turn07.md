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
  have hr {a b c : Type} [Fintype b] (V : Matrix a b ℝ) (W : Matrix b c ℝ) :
      V * (δ • W) = δ • (V * W) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hl {a b c : Type} [Fintype b] (V : Matrix a b ℝ) (W : Matrix b c ℝ) :
      (δ • V) * W = δ • (V * W) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  simp only [splitTraceBlock, Matrix.mul_add, Matrix.add_mul, hr, hl, Matrix.mul_one,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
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

theorem split_closed_schur_test {r k : Type} [Fintype r] [Fintype k]
    [DecidableEq r] [DecidableEq k] (H : Matrix r r ℝ) {B : Matrix k k ℝ}
    (hB : B.PosSemidef) (K : Matrix r k ℝ) :
    (∀ S : Matrix r r ℝ, S.IsSymm → S.trace = 0 →
      ∀ Y : Matrix k r ℝ, 0 ≤ splitTraceBlock H S B K Y) ↔
    (∀ δ : ℝ, 0 < δ → ∀ S : Matrix r r ℝ, S.IsSymm → S.trace = 0 →
      0 ≤ (S.transpose *
        (H + δ • 1 - K * (B + δ • 1)⁻¹ * K.transpose) * S).trace) := by
  rw [split_trace_regularize]
  apply forall_congr'
  intro δ
  apply forall_congr'
  intro hδ
  let T := B + δ • (1 : Matrix k k ℝ)
  have hT : T.PosDef := by
    change (B + δ • (1 : Matrix k k ℝ)).PosDef
    rw [add_comm]
    exact ((Matrix.PosDef.one : (1 : Matrix k k ℝ).PosDef).smul hδ).add_posSemidef hB
  have ht : T.transpose = T := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hT.isHermitian i) j
  let C := T⁻¹ * K.transpose
  have hc : T * C = K.transpose := by
    dsimp only [C]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hT.det_pos.ne'),
      Matrix.one_mul]
  have hct : C.transpose * T = K := by
    simpa only [Matrix.transpose_mul, ht, Matrix.transpose_transpose] using
      congrArg Matrix.transpose hc
  have htest := split_trace_schur_test (H + δ • 1) hT.posSemidef C
  rw [hct] at htest
  simpa only [C, T, Matrix.mul_assoc] using htest
```
