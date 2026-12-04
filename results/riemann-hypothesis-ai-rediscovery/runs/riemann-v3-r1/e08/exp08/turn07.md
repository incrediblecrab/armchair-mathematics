```lean
open scoped Matrix BigOperators

theorem mertensGram_shifted_kernel (n : ℕ) (b : ℝ) (hb : 0 < b)
    (x : Fin n → ℝ)
    (hx : ∀ i : Fin n, (∑ j : Fin n, x j / (b + (i.val : ℝ) + j.val)) = 0) :
    ∀ j, x j = 0 := by
  induction n generalizing b with
  | zero => exact fun j => Fin.elim0 j
  | succ n ih =>
    let z (j : Fin n) := ((j.val : ℝ) + 1) * x j.succ / (b + ((j.val : ℝ) + 1))
    have hx0 : (∑ j : Fin (n + 1), x j / (b + j.val)) = 0 := by
      simpa using hx 0
    have splitRow (I J X : ℝ) (hi : 0 < I) (hj : 0 ≤ J) :
        I / (b + I) * (J * X / (b + J) / (b + I + J)) =
          X / (b + I + J) - b / (b + I) * (X / (b + J)) := by
      field_simp [show b + I ≠ 0 by linarith, show b + J ≠ 0 by linarith,
        show b + I + J ≠ 0 by linarith] <;> ring
    have hw (i : Fin n) :
        (∑ j : Fin (n + 1), (j.val : ℝ) * x j / (b + j.val) /
          (b + (i.succ.val : ℝ) + j.val)) = 0 := by
      let I : ℝ := i.succ.val
      have hi : 0 < I := by
        change 0 < ((i.val + 1 : ℕ) : ℝ)
        positivity
      have H : I / (b + I) * (∑ j : Fin (n + 1), (j.val : ℝ) * x j /
          (b + j.val) / (b + I + j.val)) = 0 := calc
        _ = ∑ j : Fin (n + 1), (x j / (b + I + j.val) -
            b / (b + I) * (x j / (b + j.val))) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun j _ => splitRow I j.val (x j) hi (by positivity))
        _ = 0 := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hx0, mul_zero, sub_zero]
          exact hx i.succ
      exact (mul_eq_zero.mp H).resolve_left (div_ne_zero hi.ne' (by positivity))
    have hzi (i : Fin n) :
        (∑ j : Fin n, z j / ((b + 2) + (i.val : ℝ) + j.val)) = 0 := calc
      _ = ∑ j : Fin n, (j.succ.val : ℝ) * x j.succ / (b + j.succ.val) /
          (b + (i.succ.val : ℝ) + j.succ.val) := by
            apply Finset.sum_congr rfl
            intro j _
            simp only [z, Fin.val_succ, Nat.cast_succ]
            congr 1 <;> ring
      _ = 0 := by
        have h := hw i
        rw [Fin.sum_univ_succ] at h
        simpa only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_div, zero_add] using h
    have hz : ∀ j : Fin n, z j = 0 := ih (b + 2) (by linarith) z hzi
    have tail (j : Fin n) : x j.succ = 0 := by
      have he : ((j.val : ℝ) + 1) * x j.succ / (b + ((j.val : ℝ) + 1)) = 0 := hz j
      have hnum := (div_eq_zero_iff.mp he).resolve_right (by positivity)
      exact (mul_eq_zero.mp hnum).resolve_left (by positivity)
    have hzero : x 0 = 0 := by
      rw [Fin.sum_univ_succ] at hx0
      simpa [tail, div_eq_zero_iff, hb.ne'] using hx0
    exact Fin.cases hzero tail

noncomputable def mertensGramMatrix (α : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => 1 / (2 * ((2 - α) + (i.val : ℝ) + j.val))

theorem mertensGramMatrix_kernel {α : ℝ} (hα : α < 2) (n : ℕ) (x : Fin n → ℝ)
    (hx : mertensGramMatrix α n *ᵥ x = 0) : x = 0 := by
  have hb : 0 < 2 - α := sub_pos.mpr hα
  apply funext
  apply mertensGram_shifted_kernel n (2 - α) hb x
  intro i
  calc
    _ = 2 * (mertensGramMatrix α n *ᵥ x) i := by
      change _ = 2 * ∑ j : Fin n, (1 / (2 * ((2 - α) + (i.val : ℝ) + j.val))) * x j
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hp : (2 - α) + (i.val : ℝ) + j.val ≠ 0 := by positivity
      field_simp [hp] <;> ring
    _ = 0 := by simp [hx]

theorem mertensGramMatrix_isUnit_det {α : ℝ} (hα : α < 2) (n : ℕ) :
    IsUnit (mertensGramMatrix α n).det := by
  let G := mertensGramMatrix α n
  change IsUnit G.det
  apply isUnit_iff_ne_zero.mpr
  intro hd
  have hv : ∃ v : Fin n → ℝ, v ≠ 0 ∧ G *ᵥ v = 0 := by
    first
    | exact Matrix.exists_mulVec_eq_zero_iff.mpr hd
    | exact (Matrix.exists_mulVec_eq_zero_iff G).mpr hd
    | exact Matrix.exists_mulVec_eq_zero_iff.mp hd
    | exact?
  obtain ⟨v, hne, hker⟩ := hv
  exact hne (mertensGramMatrix_kernel hα n v hker)
```
