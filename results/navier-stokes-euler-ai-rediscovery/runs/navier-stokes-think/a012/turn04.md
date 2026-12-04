```lean
open Set MeasureTheory
open scoped Interval

/-- On any increasing time mesh approaching breakdown, infinitely many windows
have angular cost exceeding `k` times their logarithmic scale change, for
every `k < 1/2`. The mesh need not have a fixed ratio. -/
theorem late_window_angular_cost_of_logarithmic_bound
    {a T C D : ℝ} {angular : ℝ → ℝ} {τ : ℕ → ℝ}
    (hC : 0 < C)
    (hi : ∀ t ∈ Ico a T, IntervalIntegrable angular volume a t)
    (hcost : ∀ t ∈ Ico a T,
      -Real.log (2 * C * (T - t)) / 2 - D ≤ ∫ s in a..t, angular s)
    (hτ : ∀ n, τ n ∈ Ico a T)
    (hnear : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, T - τ n < ε)
    {k : ℝ} (hk : k < 1 / 2) (N : ℕ) :
    ∃ n ≥ N, k * Real.log ((T - τ n) / (T - τ (n + 1))) <
      ∫ s in τ n..τ (n + 1), angular s := by
  let L (n : ℕ) : ℝ := Real.log (T - τ n)
  let G (n : ℕ) : ℝ := (∫ s in a..τ n, angular s) + k * L n
  have hpos (n : ℕ) : 0 < T - τ n := sub_pos.mpr (hτ n).2
  by_contra! hsmall
  have step (n : ℕ) (hn : N ≤ n) : G (n + 1) ≤ G n := by
    have hi₀ := hi (τ n) (hτ n)
    have hi₁ := hi (τ (n + 1)) (hτ (n + 1))
    have hsum := intervalIntegral.integral_add_adjacent_intervals hi₀ (hi₀.symm.trans hi₁)
    have hw := hsmall n hn
    rw [Real.log_div (hpos n).ne' (hpos (n + 1)).ne', mul_sub] at hw
    change (∫ s in τ n..τ (n + 1), angular s) ≤ k * L n - k * L (n + 1) at hw
    change (∫ s in a..τ (n + 1), angular s) + k * L (n + 1) ≤
      (∫ s in a..τ n, angular s) + k * L n
    rw [← hsum]
    linarith only [hw]
  have tail (j : ℕ) : G (N + j) ≤ G N := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (step (N + j) (by omega)).trans ih
  let d : ℝ := 1 / 2 - k
  have hd : 0 < d := sub_pos.mpr hk
  let M : ℝ := (G N + D + Real.log (2 * C) / 2) / d
  obtain ⟨n, hn, hgap⟩ := hnear (Real.exp (-M)) (Real.exp_pos _) N
  have hL : L n < -M := by
    simpa only [L, Real.log_exp] using Real.log_lt_log (hpos n) hgap
  have hM : M < -L n := by linarith only [hL]
  have hlarge : G N + D + Real.log (2 * C) / 2 < -L n / 2 + k * L n := calc
    _ < -L n * d := (div_lt_iff₀ hd).1 hM
    _ = _ := by dsimp only [d]; ring
  have hscale : 0 < 2 * C := by positivity
  have hlo := hcost (τ n) (hτ n)
  rw [Real.log_mul hscale.ne' (hpos n).ne'] at hlo
  change -(Real.log (2 * C) + L n) / 2 - D ≤ (∫ s in a..τ n, angular s) at hlo
  have hub := tail (n - N)
  rw [show N + (n - N) = n by omega] at hub
  change (∫ s in a..τ n, angular s) + k * L n ≤ G N at hub
  linarith only [hlarge, hlo, hub]
```
