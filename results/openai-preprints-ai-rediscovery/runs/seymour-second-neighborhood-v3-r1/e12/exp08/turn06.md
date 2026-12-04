```lean
namespace DeletionSign

open _root_.Problem.Problem.PooledGlue

variable {V : Type} [Fintype V]

private theorem no_glue_of_strict (A : Matrix V V ℤ) (w : V → ℤ)
    (hw : ∀ j, 0 < w j) (hg : ∀ i, 0 < ∑ j, A i j * w j) :
    ¬ Glues A := by
  rintro ⟨c, hc, ⟨i, hi⟩, hres⟩
  have hp : 0 < ∑ k, c k * (∑ j, A k j * w j) :=
    Finset.sum_pos' (fun k _ => mul_nonneg (hc k) (hg k).le)
      ⟨i, Finset.mem_univ _, mul_pos hi (hg i)⟩
  simp_rw [Finset.mul_sum, ← mul_assoc] at hp
  rw [Finset.sum_comm] at hp
  simp_rw [← Finset.sum_mul] at hp
  exact hp.not_ge (Finset.sum_nonpos fun j _ =>
    mul_nonpos_of_nonpos_of_nonneg (hres j) (hw j).le)

theorem det_pos_of_strict [DecidableEq V] (R : Matrix V V ℤ) (w : V → ℤ)
    (hw : ∀ j, 0 < w j) (hg : ∀ i, 0 < ∑ j, R i j * w j)
    (hoff : ∀ i j, j ≠ i → R i j ≤ 0) : 0 < R.det := by
  classical
  let T (s : Finset V) : Matrix V V ℤ := fun i j =>
    if i ∈ s then R i j else (1 : Matrix V V ℤ) i j
  have pos (s : Finset V) : 0 < (T s).det := by
    induction s using Finset.induction_on with
    | empty =>
      have he : T ∅ = 1 := by ext i j; simp [T]
      rw [he, Matrix.det_one]
      decide
    | @insert i s hi ih =>
      let A := T (insert i s)
      change 0 < A.det
      have off (k j : V) (hne : j ≠ k) : A k j ≤ 0 := by
        by_cases hk : k ∈ insert i s
        · simpa only [A, T, if_pos hk] using hoff k j hne
        · simp only [A, T, if_neg hk]
          simp [Matrix.one_apply, hne.symm]
      have strict (k : V) : 0 < ∑ j, A k j * w j := by
        by_cases hk : k ∈ insert i s
        · simpa only [A, T, if_pos hk] using hg k
        · simp only [A, T, if_neg hk]
          simpa [Matrix.one_apply, ite_mul] using hw k
      obtain ⟨C, d, hd, _, hdiag, hCA⟩ :=
        positive_multiple A off (no_glue_of_strict A w hw strict)
      have hAC := scalar_swap hd hCA
      have he : d • A.adjugate = A.det • C := calc
        d • A.adjugate = A.adjugate * (A * C) := by
          rw [hAC, Matrix.mul_smul, mul_one]
        _ = (A.adjugate * A) * C := (mul_assoc ..).symm
        _ = A.det • C := by rw [Matrix.adjugate_mul, Matrix.smul_mul, one_mul]
      have hval : d * A.adjugate i i = A.det * C i i := by
        simpa only [Matrix.smul_apply, smul_eq_mul] using
          congrArg (fun N : Matrix V V ℤ => N i i) he
      rw [Matrix.adjugate_apply] at hval
      have hu : A.updateRow i (Pi.single i 1) = T s := by
        ext k j
        by_cases hk : k = i
        · subst k
          simp [Matrix.updateRow, Function.update, Pi.single_apply, T, hi,
            Matrix.one_apply, eq_comm]
        · simp [Matrix.updateRow, Function.update, A, T, hk]
      rw [hu] at hval
      by_contra! hn
      exact (mul_pos hd ih).not_ge (hval.trans_le
        (mul_nonpos_of_nonpos_of_nonneg hn (hdiag i).le))
  have he : T Finset.univ = R := by ext i j; simp [T]
  simpa only [he] using pos Finset.univ

private theorem pool_strict (Y M : Matrix V V ℤ) (w : V → ℤ)
    (hg : ∀ i, 0 < M.mulVec w i)
    (hy : ∀ i j, 0 ≤ Y i j) (hn : ∀ i, ∃ j, 0 < Y i j) (i : V) :
    0 < ∑ j, (Y * M) i j * w j := by
  change 0 < (Y * M).mulVec w i
  rw [← Matrix.mulVec_mulVec]
  obtain ⟨j, hj⟩ := hn i
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hy i k) (hg k).le)
    ⟨j, Finset.mem_univ _, mul_pos hj (hg j)⟩

theorem deletion_det_product [DecidableEq V] (Y M : Matrix V V ℤ)
    (w : V → ℤ) (hw : ∀ j, 0 < w j) (hg : ∀ i, 0 < M.mulVec w i)
    (hy : ∀ i j, 0 ≤ Y i j) (hn : ∀ i, ∃ j, 0 < Y i j)
    (hoff : ∀ i j, j ≠ i → (Y * M) i j ≤ 0) :
    0 < Y.det * M.det := by
  rw [← Matrix.det_mul]
  exact det_pos_of_strict _ w hw (pool_strict Y M w hg hy hn) hoff

theorem strict_transpose_of_deletion [DecidableEq V] (Y M : Matrix V V ℤ)
    (w : V → ℤ) (hw : ∀ j, 0 < w j) (hg : ∀ i, 0 < M.mulVec w i)
    (hy : ∀ i j, 0 ≤ Y i j) (hn : ∀ i, ∃ j, 0 < Y i j)
    (hoff : ∀ i j, j ≠ i → (Y * M) i j ≤ 0) :
    ∃ x : V → ℤ, (∀ i, 0 < x i) ∧ ∀ i, 0 < M.transpose.mulVec x i := by
  obtain ⟨C, d, hd, hC, _, hCR⟩ :=
    positive_multiple (Y * M) hoff
      (no_glue_of_strict _ w hw (pool_strict Y M w hg hy hn))
  let X := C * Y
  have hXM : X * M = d • 1 := by simpa only [X, mul_assoc] using hCR
  have hMX := scalar_swap hd hXM
  have hX (i j : V) : 0 ≤ X i j :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hC i k) (hy k j)
  refine ⟨fun i => ∑ j, X j i, fun i => ?_, fun i => ?_⟩
  · have hh : ∃ j, 0 < X j i := by
      by_contra! h
      have hz (j : V) : X j i = 0 := le_antisymm (h j) (hX j i)
      have h₁ : (M * X) i i = d := by rw [hMX]; simp
      have h₀ : (M * X) i i = 0 := by simp [Matrix.mul_apply, hz]
      exact hd.ne' (h₁.symm.trans h₀)
    obtain ⟨j, hj⟩ := hh
    exact Finset.sum_pos' (fun k _ => hX k i) ⟨j, Finset.mem_univ _, hj⟩
  · change 0 < ∑ k, M k i * (∑ j, X j k)
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have h (j : V) : (∑ k, M k i * X j k) = (d • (1 : Matrix V V ℤ)) j i := by
      rw [← hXM]
      change _ = ∑ k, X j k * M k i
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    simp_rw [h]
    simpa [Matrix.smul_apply, Matrix.one_apply, mul_ite] using hd

theorem paired_sign [DecidableEq V] (Y Z M : Matrix V V ℤ)
    (w : V → ℤ) (hw : ∀ j, 0 < w j) (hg : ∀ i, 0 < M.mulVec w i)
    (hy : ∀ i j, 0 ≤ Y i j) (hn : ∀ i, ∃ j, 0 < Y i j)
    (hoff : ∀ i j, j ≠ i → (Y * M) i j ≤ 0)
    (hz : ∀ i j, 0 ≤ Z i j) (hnz : ∀ i, ∃ j, 0 < Z i j)
    (hoffz : ∀ i j, j ≠ i → (Z * M.transpose) i j ≤ 0) :
    0 < Y.det * Z.det := by
  obtain ⟨x, hx, hr⟩ := strict_transpose_of_deletion Y M w hw hg hy hn hoff
  have hf := deletion_det_product Y M w hw hg hy hn hoff
  have hb := deletion_det_product Z M.transpose x hx hr hz hnz hoffz
  rw [Matrix.det_transpose] at hb
  have hprod := mul_pos hf hb
  rw [show Y.det * M.det * (Z.det * M.det) =
    (Y.det * Z.det) * M.det ^ 2 by ring] at hprod
  by_contra! hn'
  exact hprod.not_ge (mul_nonpos_of_nonpos_of_nonneg hn' (sq_nonneg _))

end DeletionSign
```
