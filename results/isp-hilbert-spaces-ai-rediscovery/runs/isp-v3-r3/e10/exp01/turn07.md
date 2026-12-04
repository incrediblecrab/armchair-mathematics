```lean
def jordanCut (k : ℕ) : Submodule ℂ (ℕ → ℂ) where
  carrier := {x | ∀ i, k ≤ i → x i = 0}
  zero_mem' := by intro i hi; rfl
  add_mem' := by
    intro x y hx hy i hi
    change x i + y i = 0
    rw [hx i hi, hy i hi, add_zero]
  smul_mem' := by
    intro c x hx i hi
    change c * x i = 0
    rw [hx i hi, mul_zero]

theorem single_jordan_invariant_iff_cut
    (d : ℕ) (c : ℂ) (w : ℕ → ℂ) (hw : ∀ i, i + 1 < d → w i ≠ 0)
    (M : Submodule ℂ (ℕ → ℂ)) (hM : M ≤ jordanCut d) :
    (∀ x ∈ M, (fun i => c * x i + w i * x (i + 1)) ∈ M) ↔
      ∃ k ≤ d, M = jordanCut k := by
  constructor
  · intro hinv
    have shift (x : ℕ → ℂ) (hx : x ∈ M) :
        (fun i => w i * x (i + 1)) ∈ M := by
      have he : (fun i => c * x i + w i * x (i + 1)) - c • x =
          (fun i => w i * x (i + 1)) := by
        funext i
        change c * x i + w i * x (i + 1) - c * x i = _
        ring
      rw [← he]
      exact M.sub_mem (hinv x hx) (M.smul_mem c hx)
    have fill : ∀ k : ℕ, k < d → ∀ x ∈ M, x ∈ jordanCut (k + 1) →
        x k ≠ 0 → jordanCut (k + 1) ≤ M := by
      intro k
      induction k with
      | zero =>
        intro hk x hx ht hn y hy
        have he : y = (y 0 / x 0) • x := by
          funext i
          change y i = (y 0 / x 0) * x i
          cases i with
          | zero => exact (div_mul_cancel₀ _ hn).symm
          | succ i => rw [hy _ (by omega), ht _ (by omega), mul_zero]
        rw [he]
        exact M.smul_mem _ hx
      | succ k ih =>
        intro hk x hx ht hn y hy
        let z : ℕ → ℂ := fun i => w i * x (i + 1)
        have hz : z ∈ jordanCut (k + 1) := by
          intro i hi
          change w i * x (i + 1) = 0
          rw [ht (i + 1) (by omega), mul_zero]
        have hlow := ih (by omega) z (shift x hx) hz
          (mul_ne_zero (hw k (by omega)) hn)
        let t := y (k + 1) / x (k + 1)
        have hy' : y - t • x ∈ jordanCut (k + 1) := by
          intro i hi
          change y i - t * x i = 0
          by_cases he : i = k + 1
          · subst i
            exact sub_eq_zero.mpr (div_mul_cancel₀ _ hn).symm
          · rw [hy i (by omega), ht i (by omega), mul_zero, sub_zero]
        simpa only [sub_add_cancel] using M.add_mem (hlow hy') (M.smul_mem t hx)
    have classify : ∀ l : ℕ, l ≤ d → M ≤ jordanCut l →
        ∃ k ≤ l, M = jordanCut k := by
      intro l
      induction l with
      | zero =>
        intro hl hm
        refine ⟨0, le_rfl, le_antisymm hm ?_⟩
        intro x hx
        have he : x = 0 := funext (fun i => hx i (Nat.zero_le i))
        rw [he]
        exact M.zero_mem
      | succ l ih =>
        intro hl hm
        by_cases h : ∃ x ∈ M, x l ≠ 0
        · obtain ⟨x, hx, hn⟩ := h
          exact ⟨l + 1, le_rfl, le_antisymm hm (fill l (by omega) x hx (hm hx) hn)⟩
        · have hlow : M ≤ jordanCut l := by
            intro x hx i hi
            by_cases he : i = l
            · subst i
              by_contra hn
              exact h ⟨x, hx, hn⟩
            · exact hm hx i (by omega)
          obtain ⟨k, hk, he⟩ := ih (by omega) hlow
          exact ⟨k, by omega, he⟩
    exact classify d le_rfl hM
  · rintro ⟨k, hk, rfl⟩ x hx i hi
    change c * x i + w i * x (i + 1) = 0
    rw [hx i hi, hx (i + 1) (by omega), mul_zero, mul_zero, add_zero]
```
