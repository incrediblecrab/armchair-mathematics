```lean
namespace DeletionSign

variable {V : Type} [Fintype V]

private theorem no_glue_of_strict (A : Matrix V V ℤ) (w : V → ℤ)
    (hw : ∀ j, 0 < w j) (hg : ∀ i, 0 < ∑ j, A i j * w j) :
    ¬ PooledGlue.Glues A := by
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
        · simp [A, T, hk, Matrix.one_apply, hne.symm]
      have strict (k : V) : 0 < ∑ j, A k j * w j := by
        by_cases hk : k ∈ insert i s
        · simpa only [A, T, if_pos hk] using hg k
        · simpa [A, T, hk, Matrix.one_apply, ite_mul] using hw k
      obtain ⟨C, d, hd, _, hdiag, hCA⟩ :=
        PooledGlue.positive_multiple A off (no_glue_of_strict A w hw strict)
      have hAC := PooledGlue.scalar_swap hd hCA
      have he : d • A.adjugate = A.det • C := calc
        d • A.adjugate = A.adjugate * (A * C) := by
          rw [hAC, Matrix.mul_smul, mul_one]
        _ = (A.adjugate * A) * C := (mul_assoc ..).symm
        _ = A.det • C := by rw [Matrix.adjugate_mul, Matrix.smul_mul, one_mul]
      have hval := congrArg (fun N : Matrix V V ℤ => N i i) he
      change d * A.adjugate i i = A.det * C i i at hval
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

end DeletionSign
```
