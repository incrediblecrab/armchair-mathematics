```lean
theorem gamma_shift_back_bound {w z : ℂ} {L A : ℝ} (M : ℕ)
    (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hw : ∀ j < M, w + (j : ℂ) ≠ 0) (hz : ∀ j < M, z + (j : ℂ) ≠ 0)
    (hfac : ∀ j < M, ‖z + (j : ℂ)‖ ≤ L * ‖w + (j : ℂ)‖)
    (hend : ‖Complex.Gamma (w + (M : ℂ))‖ ≤ A * ‖Complex.Gamma (z + (M : ℂ))‖) :
    ‖Complex.Gamma w‖ ≤ L ^ M * A * ‖Complex.Gamma z‖ := by
  induction M generalizing A with
  | zero => simpa using hend
  | succ j ih =>
    have shift (s : ℂ) (hs : s + (j : ℂ) ≠ 0) :
        ‖Complex.Gamma (s + (j.succ : ℂ))‖ =
          ‖s + (j : ℂ)‖ * ‖Complex.Gamma (s + (j : ℂ))‖ := by
      rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hs, norm_mul]
    have hw' := hw j (Nat.lt_succ_self j)
    rw [shift w hw', shift z (hz j (Nat.lt_succ_self j))] at hend
    have hnext : ‖Complex.Gamma (w + (j : ℂ))‖ ≤
        (L * A) * ‖Complex.Gamma (z + (j : ℂ))‖ := by
      by_contra! h
      have ht := mul_lt_mul_of_pos_left h (norm_pos_iff.mpr hw')
      have hf := mul_le_mul_of_nonneg_right (hfac j (Nat.lt_succ_self j))
        (mul_nonneg hA (norm_nonneg (Complex.Gamma (z + (j : ℂ)))))
      nlinarith only [ht, hf, hend]
    calc
      _ ≤ L ^ j * (L * A) * ‖Complex.Gamma z‖ :=
        ih (mul_nonneg hL hA) (fun i hi => hw i (by omega))
          (fun i hi => hz i (by omega)) (fun i hi => hfac i (by omega)) hnext
      _ = _ := by rw [pow_succ]; ring

theorem gamma_shift_forward_bound {s : ℂ} (hs : 0 < s.re) (d : ℕ) :
    ‖Complex.Gamma (s + (d : ℂ))‖ ≤
      (‖s‖ + (d : ℝ)) ^ d * ‖Complex.Gamma s‖ := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hn : s + (d : ℂ) ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      simp at h'
      linarith [Nat.cast_nonneg (α := ℝ) d]
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hn, norm_mul, Nat.cast_succ]
    have hnorm : ‖s + (d : ℂ)‖ ≤ ‖s‖ + (d : ℝ) := by
      simpa using norm_add_le s (d : ℂ)
    have hmono : (‖s‖ + (d : ℝ)) ^ d ≤ (‖s‖ + ((d : ℝ) + 1)) ^ d :=
      pow_le_pow_left₀ (by positivity) (by linarith) d
    calc
      _ ≤ (‖s‖ + ((d : ℝ) + 1)) *
          ((‖s‖ + ((d : ℝ) + 1)) ^ d * ‖Complex.Gamma s‖) :=
        mul_le_mul (hnorm.trans (by linarith))
          (ih.trans (mul_le_mul_of_nonneg_right hmono (norm_nonneg _)))
          (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_succ']; ring

theorem gamma_shift_factor_bound {z w : ℂ} {Y : ℝ} (hY : 0 < Y) (j : ℕ)
    (hw : Y ≤ ‖w + (j : ℂ)‖) :
    ‖z + (j : ℂ)‖ ≤ Real.exp (‖z - w‖ / Y) * ‖w + (j : ℂ)‖ := by
  have hnorm : ‖z + (j : ℂ)‖ ≤ ‖z - w‖ + ‖w + (j : ℂ)‖ := by
    simpa only [sub_add_add_cancel] using norm_add_le (z - w) (w + (j : ℂ))
  have hdiv : 0 ≤ ‖z - w‖ / Y := by positivity
  have hid : ‖z - w‖ / Y * Y = ‖z - w‖ := div_mul_cancel₀ _ hY.ne'
  calc
    _ ≤ (‖z - w‖ / Y + 1) * ‖w + (j : ℂ)‖ := by
      nlinarith only [hnorm, hid, mul_le_mul_of_nonneg_left hw hdiv]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (norm_nonneg _)
```
