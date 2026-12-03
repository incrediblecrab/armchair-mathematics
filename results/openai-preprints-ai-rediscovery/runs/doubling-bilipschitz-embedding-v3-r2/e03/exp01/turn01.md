```lean
-- One coarse chord points from p n to p 0. Selected fine chords point
-- from p i to p (i+1). The spacings need not be equal, so the fine chords
-- can come from different dyadic scales. Feasibility here tests all cycles.
theorem chord_backtrack_budget_iff
    (p : ℕ → ℝ) (hp : Monotone p) (n : ℕ) (used : Finset ℕ)
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    (∃ f : ℕ → ℝ,
      (∀ i j : ℕ, i ≤ j → |f j - f i| ≤ p j - p i) ∧
      (∀ i ∈ used, c * (p (i + 1) - p i) ≤ f (i + 1) - f i) ∧
      c * (p n - p 0) ≤ f 0 - f n) ↔
    (1 + c) * (∑ i ∈ Finset.range n,
      if i ∈ used then p (i + 1) - p i else 0) ≤
      (1 - c) * (p n - p 0) := by
  let q (j : ℕ) : ℝ := ∑ i ∈ Finset.range j,
    if i ∈ used then p (i + 1) - p i else 0
  let F (j : ℕ) : ℝ := (1 + c) * q j - (p j - p 0)
  have hzero : F 0 = 0 := by simp [F, q]
  have slope (i : ℕ) : F (i + 1) - F i =
      if i ∈ used then c * (p (i + 1) - p i) else -(p (i + 1) - p i) := by
    have hq : q (i + 1) = q i + (if i ∈ used then p (i + 1) - p i else 0) := by
      simp only [q, Finset.sum_range_succ]
    dsimp only [F]
    rw [hq]
    by_cases hi : i ∈ used <;> simp [hi] <;> ring
  constructor
  · rintro ⟨f, hf, hused, hback⟩
    have minimal (i : ℕ) : F (i + 1) - F i ≤ f (i + 1) - f i := by
      rw [slope]
      by_cases hi : i ∈ used
      · simpa only [if_pos hi] using hused i hi
      · simpa only [if_neg hi] using
          (abs_le.mp (hf i (i + 1) (Nat.le_succ i))).1
    have hm : Monotone (fun i : ℕ => f i - F i) := by
      apply monotone_nat_of_le_succ
      intro i
      change f i - F i ≤ f (i + 1) - F (i + 1)
      linarith only [minimal i]
    have hn : f 0 - F 0 ≤ f n - F n := hm (Nat.zero_le n)
    rw [hzero] at hn
    change f 0 - 0 ≤ f n - ((1 + c) * q n - (p n - p 0)) at hn
    change (1 + c) * q n ≤ (1 - c) * (p n - p 0)
    nlinarith only [hn, hback]
  · intro hbudget
    change (1 + c) * q n ≤ (1 - c) * (p n - p 0) at hbudget
    refine ⟨F, ?_, ?_, ?_⟩
    · have localBound (i : ℕ) : |F (i + 1) - F i| ≤ p (i + 1) - p i := by
        have hd : 0 ≤ p (i + 1) - p i := sub_nonneg.mpr (hp (Nat.le_succ i))
        rw [slope]
        by_cases hi : i ∈ used
        · rw [if_pos hi, abs_of_nonneg (mul_nonneg hc hd)]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 hd
        · simp [hi, abs_of_nonneg hd]
      have hplus : Monotone (fun i : ℕ => p i + F i) := by
        apply monotone_nat_of_le_succ
        intro i
        change p i + F i ≤ p (i + 1) + F (i + 1)
        linarith only [(abs_le.mp (localBound i)).1]
      have hminus : Monotone (fun i : ℕ => p i - F i) := by
        apply monotone_nat_of_le_succ
        intro i
        change p i - F i ≤ p (i + 1) - F (i + 1)
        linarith only [(abs_le.mp (localBound i)).2]
      intro i j hij
      have ha : p i + F i ≤ p j + F j := hplus hij
      have hb : p i - F i ≤ p j - F j := hminus hij
      exact abs_le.mpr ⟨by linarith only [ha], by linarith only [hb]⟩
    · intro i hi
      simp only [slope, if_pos hi, le_refl]
    · rw [hzero]
      change c * (p n - p 0) ≤ 0 - ((1 + c) * q n - (p n - p 0))
      nlinarith only [hbudget]
```
