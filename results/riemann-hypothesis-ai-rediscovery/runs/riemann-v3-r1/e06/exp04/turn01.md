```lean
open scoped BigOperators

noncomputable def primMobM (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n, ArithmeticFunction.moebius (j + 1)

noncomputable def primMobA (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n,
    ArithmeticFunction.moebius (j + 1) * ((n : ℤ) - ((j + 1 : ℕ) : ℤ))

theorem primMob_shell_four :
    (∑ n ∈ Finset.Ico 4 8,
      (3 * primMobA n ^ 2 + 3 * primMobA n * primMobM n + primMobM n ^ 2)) = 127 := by
  decide +kernel

theorem primMob_dilation_row (x : ℝ) (n D K : ℕ) (hn : 0 < n) :
    (∑ j ∈ Finset.range (K + 1), (x - (n : ℝ) * ((D : ℝ) + j))) =
      (x - (n : ℝ) * D)^2 / (2 * n) + (x - (n : ℝ) * D) / 2 +
      (n : ℝ) / 2 * (x / n - D - K) * (1 - (x / n - D - K)) := by
  have hsum (k : ℕ) :
      (∑ j ∈ Finset.range (k + 1), (x - (n : ℝ) * ((D : ℝ) + j))) =
        ((k : ℝ) + 1) * (x - (n : ℝ) * D) - (n : ℝ) * k * (k + 1) / 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [hsum]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [hn'] <;> ring

example (k : ℕ) :
    ∑ d ∈ k.divisors, ArithmeticFunction.moebius d =
      (if k = 1 then 1 else 0) := by exact?
```
