```lean
theorem gram_signed_sum_witness
    {X : Type} [AddCommGroup X] (q : X → ℝ)
    (hpar : ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b)
    (x : ℕ → X) (n : ℕ) :
    ∃ s : ℕ → Bool, q 0 + ∑ i ∈ Finset.range n, q (x i) ≤
      q (∑ i ∈ Finset.range n, if s i = true then x i else -x i) := by
  classical
  induction n with
  | zero => exact ⟨fun _ => true, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    let a := ∑ i ∈ Finset.range n, if s i = true then x i else -x i
    change q 0 + ∑ i ∈ Finset.range n, q (x i) ≤ q a at hs
    let t (b : Bool) (i : ℕ) := if i = n then b else s i
    have extend (b : Bool) :
        (∑ i ∈ Finset.range (n + 1), if t b i = true then x i else -x i) =
          a + (if b = true then x n else -x n) := by
      have hpre :
          (∑ i ∈ Finset.range n, if t b i = true then x i else -x i) = a := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [t, (Finset.mem_range.mp hi).ne]
      rw [Finset.sum_range_succ, hpre]
      simp [t]
    by_cases h : q a + q (x n) ≤ q (a + x n)
    · refine ⟨t true, ?_⟩
      rw [extend, Finset.sum_range_succ]
      simp only [if_true]
      linarith
    · refine ⟨t false, ?_⟩
      rw [extend, Finset.sum_range_succ]
      simp only [Bool.false_eq_true, if_false, ← sub_eq_add_neg]
      linarith [hpar a (x n)]

theorem gram_finite_cube_obstruction
    {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (A : X → Y) (q : X → ℝ) (hzero : q 0 = 0)
    (hpar : ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b)
    (x : ℕ → X) (n : ℕ) (C : ℝ)
    (hlower : ∀ i < n, ‖A (x i)‖ ^ 2 ≤ q (x i))
    (hupper : ∀ s : ℕ → Bool,
      q (∑ i ∈ Finset.range n, if s i = true then x i else -x i) ≤ C ^ 2) :
    ∑ i ∈ Finset.range n, ‖A (x i)‖ ^ 2 ≤ C ^ 2 := by
  obtain ⟨s, hs⟩ := gram_signed_sum_witness q hpar x n
  rw [hzero, zero_add] at hs
  exact (Finset.sum_le_sum fun i hi => hlower i (Finset.mem_range.mp hi)).trans
    (hs.trans (hupper s))
```
