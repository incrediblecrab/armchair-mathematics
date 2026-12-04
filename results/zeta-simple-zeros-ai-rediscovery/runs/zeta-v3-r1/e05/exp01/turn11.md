```lean
open MeasureTheory Set
open scoped Interval

private theorem unit_cpow_le {x : ℝ} (hx : x ∈ Icc 0 1)
    {s : ℂ} (hs : 0 ≤ s.re) : ‖(x : ℂ) ^ s‖ ≤ 1 := by
  rcases eq_or_lt_of_le hx.1 with h | h
  · subst x
    by_cases h0 : s = 0
    · simp [h0]
    · simp [Complex.zero_cpow h0]
  · rw [Complex.norm_cpow_eq_rpow_re_of_pos h]
    exact Real.rpow_le_one hx.1 hx.2 hs

private theorem gamma_beta_le {w v : ℂ} (hw : 1 ≤ w.re) (hv : 1 ≤ v.re) :
    ‖Complex.Gamma w‖ * ‖Complex.Gamma v‖ ≤ ‖Complex.Gamma (w + v)‖ := by
  have H : ‖Complex.betaIntegral w v‖ ≤ 1 := by
    unfold Complex.betaIntegral
    apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) ?_) (by norm_num)
    intro x hx
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hu := unit_cpow_le (show x ∈ Icc (0 : ℝ) 1 from ⟨hx.1.le, hx.2⟩)
      (s := w - 1) (by simpa using sub_nonneg.mpr hw)
    have ht := unit_cpow_le (show 1 - x ∈ Icc (0 : ℝ) 1 from
      ⟨sub_nonneg.mpr hx.2, by linarith [hx.1]⟩) (s := v - 1) (by simpa using sub_nonneg.mpr hv)
    push_cast at ht
    simpa only [one_mul, norm_mul, Complex.ofReal_sub, Complex.ofReal_one] using
      mul_le_mul hu ht (norm_nonneg _) zero_le_one
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by linarith) (by linarith),
    norm_div, norm_mul] at H
  have hn := Complex.Gamma_ne_zero_of_re_pos
    (show 0 < (w + v).re by rw [Complex.add_re]; linarith)
  simpa using (div_le_iff₀ (norm_pos_iff.mpr hn)).mp H

private theorem shift_back {w z : ℂ} {L A : ℝ} (M : ℕ)
    (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hw : ∀ j < M, w + (j : ℂ) ≠ 0) (hz : ∀ j < M, z + (j : ℂ) ≠ 0)
    (hf : ∀ j < M, ‖z + (j : ℂ)‖ ≤ L * ‖w + (j : ℂ)‖)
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
      have hb := mul_le_mul_of_nonneg_right (hf j (Nat.lt_succ_self j))
        (mul_nonneg hA (norm_nonneg (Complex.Gamma (z + (j : ℂ)))))
      nlinarith only [ht, hb, hend]
    calc
      _ ≤ L ^ j * (L * A) * ‖Complex.Gamma z‖ :=
        ih (mul_nonneg hL hA) (fun i hi => hw i (by omega))
          (fun i hi => hz i (by omega)) (fun i hi => hf i (by omega)) hnext
      _ = _ := by rw [pow_succ]; ring

private theorem shift_forward {s : ℂ} (hs : 0 < s.re) (d : ℕ) :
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

theorem gamma_packet_bound {w z : ℂ} (M d : ℕ) {Y B : ℝ}
    (hY : 0 < Y) (hB : 0 ≤ B)
    (hz : ∀ j < M, z + (j : ℂ) ≠ 0) (hw : ∀ j < M, Y ≤ ‖w + (j : ℂ)‖)
    (hwM : 1 ≤ (w + (M : ℂ)).re) (hzM : 0 < (z + (M : ℂ)).re)
    (hgap : 1 ≤ (z + (d : ℂ) - w).re)
    (hrec : 1 ≤ B * ‖Complex.Gamma (z + (d : ℂ) - w)‖) :
    ‖Complex.Gamma w‖ ≤
      Real.exp (‖z - w‖ / Y) ^ M * (B * (‖z + (M : ℂ)‖ + (d : ℝ)) ^ d) *
        ‖Complex.Gamma z‖ := by
  apply shift_back M (Real.exp_pos _).le (by positivity)
    (fun j hj => norm_pos_iff.mp (hY.trans_le (hw j hj))) hz
  · intro j hj
    have hnorm : ‖z + (j : ℂ)‖ ≤ ‖z - w‖ + ‖w + (j : ℂ)‖ := by
      calc
        _ = ‖(z - w) + (w + (j : ℂ))‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have hid := div_mul_cancel₀ ‖z - w‖ hY.ne'
    calc
      _ ≤ (‖z - w‖ / Y + 1) * ‖w + (j : ℂ)‖ := by
        nlinarith only [hnorm, hid, mul_le_mul_of_nonneg_left (hw j hj)
          (show 0 ≤ ‖z - w‖ / Y by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (norm_nonneg _)
  · have hb := gamma_beta_le hwM hgap
    rw [show w + (M : ℂ) + (z + (d : ℂ) - w) = (z + (M : ℂ)) + (d : ℂ) by abel] at hb
    have hg := mul_le_mul_of_nonneg_left (hb.trans (shift_forward hzM d)) hB
    have hr := mul_le_mul_of_nonneg_left hrec (norm_nonneg (Complex.Gamma (w + (M : ℂ))))
    nlinarith only [hg, hr]
```
