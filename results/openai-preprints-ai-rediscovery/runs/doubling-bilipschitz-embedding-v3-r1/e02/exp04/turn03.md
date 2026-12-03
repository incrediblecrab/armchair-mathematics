```lean
theorem inverse_snow_round_path {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : E) (v : ℕ → E) (t : ℕ → ℝ) (n : ℕ) (e δ : ℝ)
    (hδ : 0 ≤ δ) (h0 : t 0 = 0) (hn : t n = 1)
    (hclose : ∀ i ≤ n, ‖v i - t i • w‖ ≤ e)
    (hstep : ∀ i < n, ‖v (i+1) - v i‖ ≤ δ)
    (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ∃ i ≤ n, ‖v i - s • w‖ ≤ e + δ / 2 := by
  rcases eq_or_lt_of_le hs with he | hspos
  · refine ⟨0, Nat.zero_le _, ?_⟩
    have H := hclose 0 (Nat.zero_le n)
    rw [h0, he] at H
    linarith
  have bracket (j : ℕ) (hj : s ≤ t j) :
      ∃ i < j, t i < s ∧ s ≤ t (i+1) := by
    induction j with
    | zero => rw [h0] at hj; linarith
    | succ j ih =>
      by_cases h : s ≤ t j
      · obtain ⟨i, hi, hL, hR⟩ := ih h
        exact ⟨i, Nat.lt_succ_of_lt hi, hL, hR⟩
      · exact ⟨j, Nat.lt_succ_self j, lt_of_not_ge h, hj⟩
  obtain ⟨i, hi, hL, hR⟩ := bracket n (by rwa [hn])
  let a := (s - t i) / (t (i+1) - t i)
  have hden : 0 < t (i+1) - t i := by linarith
  have ha : 0 ≤ a := div_nonneg (by linarith) hden.le
  have ha' : a ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
  have hb : 0 ≤ 1-a := sub_nonneg.mpr ha'
  have mix : (1-a)*t i + a*t (i+1) = s := calc
    _ = t i + a*(t (i+1) - t i) := by ring
    _ = s := by dsimp [a]; rw [div_mul_cancel₀ _ hden.ne']; ring
  let z := (1-a) • v i + a • v (i+1)
  have hz : ‖z - s • w‖ ≤ e := calc
    _ = ‖(1-a) • (v i - t i • w) + a • (v (i+1) - t (i+1) • w)‖ := by
      rw [← mix]
      congr 1
      dsimp [z]
      module
    _ ≤ (1-a)*e + a*e := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hb, abs_of_nonneg ha]
      exact add_le_add (mul_le_mul_of_nonneg_left (hclose i hi.le) hb)
        (mul_le_mul_of_nonneg_left (hclose (i+1) hi) ha)
    _ = e := by ring
  have reach (k : ℕ) (hk : k ≤ n) (h : ‖v k - z‖ ≤ δ/2) :
      ∃ j ≤ n, ‖v j - s • w‖ ≤ e + δ/2 := by
    refine ⟨k, hk, ?_⟩
    have H := dist_triangle (v k) z (s • w)
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at H
    linarith
  by_cases h : a ≤ 1/2
  · apply reach i hi.le
    have iden : v i - z = a • (v i - v (i+1)) := by dsimp [z]; module
    rw [iden, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, norm_sub_rev (v i)]
    linarith only [mul_le_mul h (hstep i hi) (norm_nonneg _) (by norm_num)]
  · apply reach (i+1) hi
    have iden : v (i+1) - z = (1-a) • (v (i+1) - v i) := by dsimp [z]; module
    rw [iden, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
    have hb' : 1-a ≤ 1/2 := by linarith
    linarith only [mul_le_mul hb' (hstep i hi) (norm_nonneg _) (by norm_num)]
```
