```lean
open Filter Topology

-- A bound on the loss of old vectors at a fixed horizon rules out even
-- steps tending to zero, not just paths of finite total length.
theorem pinned_cut_window_forces_jump
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (R : ℕ → H →L[ℂ] H) (u : ℕ → H) (h : H) (k : ℕ) {δ e : ℝ}
    (hδ : 0 < δ) (he : e ≤ δ ^ 2 / 2)
    (hR : ∀ n v, ‖R n v‖ ≤ ‖v‖) (hfix : ∀ n, R n (u n) = 0)
    (hpin : ∀ n, δ ≤ ‖R n h‖)
    (hcompare : ∀ j, ‖R (j + k) h‖ ^ 2 - e ≤ ‖R (j + k) (u j)‖ ^ 2) :
    ∀ j, ∃ i < k, δ / (2 * ((k : ℝ) + 1)) ≤ dist (u (j + i)) (u (j + i + 1)) := by
  intro j
  have hsep : δ / 2 ≤ ‖R (j + k) (u j)‖ := by
    by_contra! hlt
    have h₁ := pow_le_pow_left₀ hδ.le (hpin (j + k)) 2
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
    nlinarith [hcompare j, sq_pos_of_pos hδ]
  have hfar : δ / 2 ≤ dist (u j) (u (j + k)) := by
    calc
      δ / 2 ≤ ‖R (j + k) (u j)‖ := hsep
      _ = ‖R (j + k) (u j - u (j + k))‖ := by rw [map_sub, hfix, sub_zero]
      _ ≤ ‖u j - u (j + k)‖ := hR _ _
      _ = dist (u j) (u (j + k)) := (dist_eq_norm _ _).symm
  let η := δ / (2 * ((k : ℝ) + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hscale : η * (2 * ((k : ℝ) + 1)) = δ :=
    div_mul_cancel₀ _ (by positivity)
  by_contra! hsmall
  have walk (n : ℕ) (hn : n ≤ k) : dist (u j) (u (j + n)) ≤ (n : ℝ) * η := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ ≤ dist (u j) (u (j + n)) + dist (u (j + n)) (u (j + n + 1)) :=
          dist_triangle _ _ _
        _ ≤ (n : ℝ) * η + η :=
          add_le_add (ih (by omega)) (hsmall n (by omega)).le
        _ = _ := by push_cast; ring
  linarith [walk k le_rfl, show 2 * ((k : ℝ) * η) + 2 * η = δ by
    calc
      _ = η * (2 * ((k : ℝ) + 1)) := by ring
      _ = δ := hscale]

theorem pinned_cut_steps_not_asymptotically_regular
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (R : ℕ → H →L[ℂ] H) (u : ℕ → H) (h : H) (k : ℕ) {δ e : ℝ}
    (hδ : 0 < δ) (he : e ≤ δ ^ 2 / 2)
    (hR : ∀ n v, ‖R n v‖ ≤ ‖v‖) (hfix : ∀ n, R n (u n) = 0)
    (hpin : ∀ n, δ ≤ ‖R n h‖)
    (hcompare : ∀ j, ‖R (j + k) h‖ ^ 2 - e ≤ ‖R (j + k) (u j)‖ ^ 2) :
    ¬ Tendsto (fun j => dist (u j) (u (j + 1))) atTop (𝓝 0) := by
  intro ht
  have hη : 0 < δ / (2 * ((k : ℝ) + 1)) := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht _ hη
  obtain ⟨i, _, hi⟩ :=
    pinned_cut_window_forces_jump R u h k hδ he hR hfix hpin hcompare N
  have hb := hN (N + i) (Nat.le_add_right N i)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hb
  exact (not_lt_of_ge hi) hb
```
