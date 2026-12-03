```lean
namespace DyadicRestart

def kernel (j k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (max j k - min j k)

theorem kernel_symm (j k : ℕ) : kernel j k = kernel k j := by
  unfold kernel
  rw [max_comm j k, min_comm j k]

private theorem kernel_shift (j k : ℕ) :
    kernel (j + 1) (k + 1) = kernel j k := by
  unfold kernel
  have h : max (j + 1) (k + 1) - min (j + 1) (k + 1) =
      max j k - min j k := by omega
  rw [h]

private theorem geom_bound (n : ℕ) :
    (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k) ≤ 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_succ, ← Finset.sum_mul, pow_zero]
    linarith

theorem row_bound (j n : ℕ) :
    (∑ k ∈ Finset.range n, kernel j k) ≤ 3 - (1 / 2 : ℝ) ^ j := by
  induction j generalizing n with
  | zero =>
    calc
      _ ≤ 2 := by simpa [kernel] using geom_bound n
      _ = _ := by norm_num
  | succ j ih =>
    cases n with
    | zero =>
      have h := ih 0
      simp only [Finset.range_zero, Finset.sum_empty] at h ⊢
      rw [pow_succ]
      linarith
    | succ n =>
      rw [Finset.sum_range_succ']
      have h0 : kernel (j + 1) 0 = (1 / 2 : ℝ) ^ (j + 1) := by simp [kernel]
      simp only [kernel_shift, h0, pow_succ]
      linarith [ih n]

theorem finite_square_bound (n : ℕ) (a : ℕ → ℝ) :
    (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, kernel j k * a j * a k) ≤
      3 * ∑ j ∈ Finset.range n, (a j) ^ 2 := by
  have hrow :
      (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, kernel j k * (a j) ^ 2) ≤
        3 * ∑ j ∈ Finset.range n, (a j) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      ((row_bound j n).trans (sub_le_self _ (by positivity))) (sq_nonneg _)
  have hswap :
      (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, kernel j k * (a k) ^ 2) =
      (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, kernel j k * (a j) ^ 2) := by
    calc
      _ = ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n, kernel j k * (a k) ^ 2 :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        rw [kernel_symm k j]
  have hterm (j k : ℕ) :
      2 * (kernel j k * a j * a k) ≤
        kernel j k * (a j) ^ 2 + kernel j k * (a k) ^ 2 := by
    have hk : 0 ≤ kernel j k := by unfold kernel; positivity
    nlinarith only [mul_nonneg hk (sq_nonneg (a j - a k))]
  have hsum :
      (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, 2 * (kernel j k * a j * a k)) ≤
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (kernel j k * (a j) ^ 2 + kernel j k * (a k) ^ 2) :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hterm j k
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  rw [hswap] at hsum
  linarith only [hsum, hrow]

end DyadicRestart
```
