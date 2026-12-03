```lean
-- Three copies allow two nonzero boundary weights +a and -a to cancel
-- under compression to the repeated old block. The fine shift still has
-- a single Jordan chain. This lemma classifies all its invariant cuts.
theorem weighted_jordan_invariant_cuts
    {n : ℕ} (A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (w : Fin n → ℂ) (hw : ∀ i, w i ≠ 0)
    (hzero : ∀ (x : Fin n → ℂ) (i : Fin n), (i : ℕ) = 0 → A x i = 0)
    (hnext : ∀ (x : Fin n → ℂ) (i j : Fin n),
      (j : ℕ) = (i : ℕ) + 1 → A x j = w i * x i)
    (M : Submodule ℂ (Fin n → ℂ)) (hinv : ∀ x ∈ M, A x ∈ M) :
    ∃ k : ℕ, k ≤ n ∧ ∀ x : Fin n → ℂ,
      x ∈ M ↔ ∀ i : Fin n, (i : ℕ) < k → x i = 0 := by
  classical
  let F (k : ℕ) (x : Fin n → ℂ) := ∀ i : Fin n, (i : ℕ) < k → x i = 0
  have shift (k : ℕ) (x : Fin n → ℂ) (hx : F k x) : F (k + 1) (A x) := by
    intro i hi
    by_cases h0 : (i : ℕ) = 0
    · exact hzero x i h0
    · let j : Fin n := ⟨(i : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
      have hij : (i : ℕ) = (j : ℕ) + 1 := by dsimp [j]; omega
      rw [hnext x j i hij, hx j (by omega), mul_zero]
  have fill (b : ℕ) : ∀ (k : ℕ) (hk : k < n), n ≤ k + b →
      ∀ x : Fin n → ℂ, x ∈ M → F k x → x ⟨k, hk⟩ ≠ 0 →
      ∀ y : Fin n → ℂ, F k y → y ∈ M := by
    induction b with
    | zero => intro k hk hb; omega
    | succ b ih =>
      intro k hk hb x hxm hx hxk y hy
      let i : Fin n := ⟨k, hk⟩
      let a := y i / x i
      let z := y - a • x
      have hz : F (k + 1) z := by
        intro t ht
        by_cases he : (t : ℕ) = k
        · have het : t = i := Fin.ext he
          subst t
          change y i - (y i / x i) * x i = 0
          rw [div_mul_cancel₀ _ (show x i ≠ 0 from hxk), sub_self]
        · have ht' : (t : ℕ) < k := by omega
          change y t - a * x t = 0
          rw [hy t ht', hx t ht', mul_zero, sub_self]
      have hzm : z ∈ M := by
        by_cases hn : k + 1 < n
        · let l : Fin n := ⟨k + 1, hn⟩
          have hnz : A x l ≠ 0 := by
            rw [hnext x i l rfl]
            exact mul_ne_zero (hw i) hxk
          exact ih (k + 1) hn (by omega) (A x) (hinv x hxm)
            (shift k x hx) hnz z hz
        · have he : z = 0 := by
            funext t
            exact hz t (lt_of_lt_of_le t.isLt (by omega))
          rw [he]
          exact M.zero_mem
      simpa only [z, sub_add_cancel] using M.add_mem hzm (M.smul_mem a hxm)
  by_cases hex : ∃ k : ℕ, ∃ (hk : k < n) (x : Fin n → ℂ),
      x ∈ M ∧ x ⟨k, hk⟩ ≠ 0
  · let k := Nat.find hex
    obtain ⟨hk, x, hxm, hxk⟩ := Nat.find_spec hex
    have hm (v : Fin n → ℂ) (hv : v ∈ M) : F k v := by
      intro i hi
      by_contra hn
      have hi' : ∃ (h : (i : ℕ) < n) (u : Fin n → ℂ),
          u ∈ M ∧ u ⟨(i : ℕ), h⟩ ≠ 0 := ⟨i.isLt, v, hv, hn⟩
      exact (not_le_of_gt hi) (Nat.find_min' hex hi')
    exact ⟨k, hk.le, fun y =>
      ⟨hm y, fill n k hk (by omega) x hxm (hm x hxm) hxk y⟩⟩
  · refine ⟨n, le_rfl, fun v => ⟨?_, ?_⟩⟩
    · intro hv i _
      by_contra hn
      exact hex ⟨(i : ℕ), i.isLt, v, hv, hn⟩
    · intro hv
      have he : v = 0 := by
        funext i
        exact hv i i.isLt
      rw [he]
      exact M.zero_mem
```
