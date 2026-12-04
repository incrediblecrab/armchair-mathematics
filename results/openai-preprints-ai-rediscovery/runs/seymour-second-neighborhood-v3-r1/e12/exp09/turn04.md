```lean
namespace JointMinor

abbrev Survivor {V : Type} (d e : V) := {t : V // t ≠ d ∧ t ≠ e}

abbrev survivingBlock {V : Type} (M : Matrix V V ℚ) (d e : V) :
    Matrix (Survivor d e) (Survivor d e) ℚ :=
  M.submatrix Subtype.val Subtype.val

private def pairEquiv {V : Type} [DecidableEq V] (d e : V) (hde : d ≠ e) :
    (Fin 2 ⊕ Survivor d e) ≃ V where
  toFun
    | .inl k => if k = 0 then d else e
    | .inr t => t.val
  invFun x := if a : x = d then Sum.inl 0 else
    if b : x = e then Sum.inl 1 else Sum.inr ⟨x, a, b⟩
  left_inv := by
    rintro (k | t)
    · fin_cases k <;> simp [hde, Ne.symm hde]
    · simp [t.property.1, t.property.2]
  right_inv := by
    intro x
    by_cases hd : x = d
    · subst x
      simp
    · by_cases he : x = e
      · subst x
        simp [hd]
      · simp [hd, he]

theorem jacobi_blocks {D H : Type} [Fintype D] [Fintype H] [DecidableEq D] [DecidableEq H]
    (M B : Matrix (D ⊕ H) (D ⊕ H) ℚ) (hMB : M * B = 1) :
    (M.submatrix Sum.inr Sum.inr).det = M.det * (B.submatrix Sum.inl Sum.inl).det := by
  let T : Matrix (D ⊕ H) (D ⊕ H) ℚ := Matrix.fromBlocks 1 0
    (M.submatrix Sum.inr Sum.inl) (M.submatrix Sum.inr Sum.inr)
  have hTB : T * B = Matrix.fromBlocks (B.submatrix Sum.inl Sum.inl)
        (B.submatrix Sum.inl Sum.inr) 0 1 := by
    ext i j
    cases i with
    | inl a =>
      have row : T (Sum.inl a) = (1 : Matrix (D ⊕ H) (D ⊕ H) ℚ) (Sum.inl a) := by
        funext k
        cases k <;> simp [T, Matrix.fromBlocks, Matrix.one_apply]
      change (∑ k, T (Sum.inl a) k * B k j) = _
      rw [row]
      change ((1 : Matrix (D ⊕ H) (D ⊕ H) ℚ) * B) (Sum.inl a) j = _
      rw [one_mul]
      cases j <;> rfl
    | inr b =>
      have row : T (Sum.inr b) = M (Sum.inr b) := by
        funext k
        cases k <;> rfl
      change (∑ k, T (Sum.inr b) k * B k j) = _
      rw [row]
      change (M * B) (Sum.inr b) j = _
      rw [hMB]
      cases j <;> simp [Matrix.fromBlocks, Matrix.one_apply]
  have hd := congrArg Matrix.det hTB
  rw [Matrix.det_mul, show T.det = (M.submatrix Sum.inr Sum.inr).det by
    simp [T, Matrix.det_fromBlocks_zero₁₂], Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one] at hd
  have hinv := congrArg Matrix.det hMB
  rw [Matrix.det_mul, Matrix.det_one] at hinv
  calc
    _ = ((M.submatrix Sum.inr Sum.inr).det * B.det) * M.det := by
      rw [mul_assoc, mul_comm B.det M.det, hinv, mul_one]
    _ = _ := by rw [hd, mul_comm]

variable {V : Type} [Fintype V] [DecidableEq V]

theorem jacobi_pair (M B : Matrix V V ℚ) (hMB : M * B = 1)
    (d e : V) (hde : d ≠ e) :
    (survivingBlock M d e).det = M.det * (B d d * B e e - B d e * B e d) := by
  let f := pairEquiv d e hde
  let A := M.submatrix f f
  let C := B.submatrix f f
  have hinv : A * C = 1 := by
    ext x y
    calc
      _ = (M * B) (f x) (f y) :=
        f.sum_comp (fun k => M (f x) k * B k (f y))
      _ = _ := by rw [hMB]; simp [Matrix.one_apply]
  have hA : A.det = M.det := by
    change (M.submatrix f f).det = M.det
    first
    | exact Matrix.det_submatrix_equiv_self f M
    | exact Matrix.det_submatrix_equiv_self M f
    | exact Matrix.det_reindex_self f.symm M
    | simp
  have hC : (C.submatrix Sum.inl Sum.inl).det =
      B d d * B e e - B d e * B e d := by
    rw [Matrix.det_fin_two]
    first | rfl | simp [C, Matrix.submatrix, f, pairEquiv]
  change (A.submatrix Sum.inr Sum.inr).det = _
  rw [jacobi_blocks A C hinv, hA, hC]

theorem square_bound (M B : Matrix V V ℚ) (hMB : M * B = 1)
    (d e : V) (hde : d ≠ e) (hdd : B d d = 0) (hee : B e e = 0)
    (c : ℚ) (hc : 0 ≤ c) (hb : c ≤ 4 * min (B d e) (B e d)) :
    c ^ 2 ≤ -16 * (survivingBlock M d e).det / M.det := by
  have hi := congrArg Matrix.det hMB
  rw [Matrix.det_mul, Matrix.det_one] at hi
  have hn : M.det ≠ 0 := by intro h; simp [h] at hi
  have h₁ : c ≤ 4 * B d e :=
    hb.trans (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num))
  have h₂ : c ≤ 4 * B e d :=
    hb.trans (mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num))
  have heq : -16 * (survivingBlock M d e).det / M.det = (4 * B d e) * (4 * B e d) := by
    rw [jacobi_pair M B hMB d e hde, hdd, hee]
    field_simp [hn] <;> ring
  rw [heq, pow_two]
  exact mul_le_mul h₁ h₂ hc (hc.trans h₁)

theorem empty_of_small_minor (M : Matrix V V ℚ) (d e : V) (L : Finset V)
    (hb : (L.card : ℚ) ^ 2 ≤ -16 * (survivingBlock M d e).det / M.det)
    (hs : -16 * (survivingBlock M d e).det / M.det < 1) : L = ∅ := by
  apply Finset.card_eq_zero.mp
  by_contra hn
  have hc : 1 ≤ L.card := Nat.one_le_iff_ne_zero.mpr hn
  have hc' : (1 : ℚ) ≤ (L.card : ℚ) := by exact_mod_cast hc
  have hsq : (1 : ℚ) ≤ (L.card : ℚ) ^ 2 := by
    simpa [pow_two] using (mul_le_mul hc' hc' (by norm_num) (by positivity))
  exact hs.not_ge (hsq.trans hb)

end JointMinor
```
