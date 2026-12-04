```lean
private theorem core_gain {A x y : ℝ} (hA : 0 ≤ A) (hx : 2 * A ≤ x)
    (hy : 0 ≤ y) (hstep : 2 * x ^ 2 - 2 * A * x ≤ y ^ 2) :
    x + (x - 2 * A) / 3 ≤ y := by
  have hp := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x + A by linarith)
  by_contra! h
  have hsq := mul_pos (sub_pos.mpr h)
    (show 0 < (x + (x - 2 * A) / 3) + y by linarith)
  nlinarith

private theorem core_slope {R : ℕ → ℝ} {A a b : ℝ} (hA : 0 ≤ A)
    (hR : ∀ n, 0 ≤ R n)
    (hstep : ∀ n, 2 * (R n) ^ 2 - 2 * A * R n ≤ (R (n+1)) ^ 2)
    (henv : ∀ n : ℕ, R n ≤ a + b * (n : ℝ))
    (j : ℕ) (hj : 2 * A ≤ R j) : (R j - 2 * A) / 3 ≤ b := by
  let d := (R j - 2 * A) / 3
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hg (n : ℕ) : R j + (n : ℝ) * d ≤ R (j+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hd
      have hs := core_gain hA (show 2 * A ≤ R (j+n) by linarith)
        (hR _) (hstep (j+n))
      rw [Nat.cast_succ, Nat.add_succ]
      dsimp [d] at ih hn ⊢
      linarith
  change d ≤ b
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_gt ((a + b * (j : ℝ) - R j) / (d - b))
  have hbig := (div_lt_iff₀ (sub_pos.mpr h)).mp hn
  have hu := henv (j+n)
  rw [Nat.cast_add] at hu
  linarith [hg n]

private theorem core_threshold {R : ℕ → ℝ} {A a b : ℝ} (hA : 0 ≤ A)
    (hb : 0 ≤ b) (hR : ∀ n, 0 ≤ R n)
    (hstep : ∀ n, 2 * (R n) ^ 2 - 2 * A * R n ≤ (R (n+1)) ^ 2)
    (henv : ∀ n : ℕ, R n ≤ a + b * (n : ℝ)) :
    ∀ j, R j ≤ 2 * A := by
  have hcap (n : ℕ) : R n ≤ (2 * A + 3 * b) + 0 * (n : ℝ) := by
    by_cases hn : 2 * A ≤ R n
    · linarith [core_slope hA hR hstep henv n hn]
    · linarith
  intro j
  by_contra! hj
  linarith [core_slope hA hR hstep hcap j hj.le]
```
