```lean
private theorem ordered_log_gap {a b X : ℝ} (ha : 1 ≤ a) (hab : a + 1 ≤ b)
    (hX : 0 ≤ X) (hp : a * b ≤ X ^ 2) :
    1 / (2 * X) ≤ Real.log b - Real.log a := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have haX : a ≤ X := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < a + X by linarith),
      mul_nonneg ha0.le (show 0 ≤ b - a by linarith)]
  have hfrac : 1 / (2 * X) ≤ (b - a) / b := by
    apply (div_le_div_iff₀ (by linarith : 0 < 2 * X) hb0).2
    nlinarith [mul_nonneg (show 0 ≤ 2 * X - 1 by linarith)
      (show 0 ≤ b - a - 1 by linarith)]
  have hid : (b - a) / b = 1 - a / b := by
    field_simp <;> ring
  have hlog := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
  rw [Real.log_div ha0.ne' hb0.ne'] at hlog
  rw [hid] at hfrac
  linarith

theorem integer_product_log_gap {a b : ℕ} {X : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (hX : 0 ≤ X)
    (hp : (a : ℝ) * (b : ℝ) ≤ X ^ 2) :
    1 / (2 * X) ≤ |Real.log ((a : ℝ) / (b : ℝ))| := by
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  rw [Real.log_div (by positivity) (by positivity)]
  rcases lt_or_gt_of_ne hne with hab | hba
  · have hstep : (a : ℝ) + 1 ≤ (b : ℝ) := by
      exact_mod_cast (show a + 1 ≤ b by omega)
    exact (ordered_log_gap ha1 hstep hX hp).trans
      (by simpa only [neg_sub] using neg_le_abs (Real.log (a : ℝ) - Real.log (b : ℝ)))
  · have hstep : (b : ℝ) + 1 ≤ (a : ℝ) := by
      exact_mod_cast (show b + 1 ≤ a by omega)
    exact (ordered_log_gap hb1 hstep hX (by simpa only [mul_comm] using hp)).trans
      (le_abs_self _)

theorem truncated_twist_phase_separation {T : ℝ} (hT : 0 < T) {h k m n : ℕ}
    (hh0 : 0 < h) (hk0 : 0 < k) (hm0 : 0 < m) (hn0 : 0 < n)
    (hh : (h : ℝ) ≤ T ^ (2 / 9 : ℝ)) (hk : (k : ℝ) ≤ T ^ (2 / 9 : ℝ))
    (hmn : (m : ℝ) * (n : ℝ) ≤ T ^ (19 / 18 : ℝ)) (hoff : h * m ≠ k * n) :
    T ^ (1 / 4 : ℝ) / 2 ≤
      T * |Real.log (((h * m : ℕ) : ℝ) / ((k * n : ℕ) : ℝ))| := by
  have hscale : T ^ (2 / 9 : ℝ) * T ^ (2 / 9 : ℝ) * T ^ (19 / 18 : ℝ) =
      (T ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_add hT, ← Real.rpow_add hT, sq, ← Real.rpow_add hT]
    norm_num
  have hp : ((h * m : ℕ) : ℝ) * ((k * n : ℕ) : ℝ) ≤ (T ^ (3 / 4 : ℝ)) ^ 2 := by
    push_cast
    calc
      _ = ((h : ℝ) * (k : ℝ)) * ((m : ℝ) * (n : ℝ)) := by ring
      _ ≤ T ^ (2 / 9 : ℝ) * T ^ (2 / 9 : ℝ) * T ^ (19 / 18 : ℝ) :=
        mul_le_mul (mul_le_mul hh hk (by positivity) (by positivity)) hmn
          (by positivity) (by positivity)
      _ = _ := hscale
  have hgap := integer_product_log_gap (Nat.mul_pos hh0 hm0) (Nat.mul_pos hk0 hn0)
    hoff (Real.rpow_nonneg hT.le _) hp
  have hquarter : T ^ (1 / 4 : ℝ) * T ^ (3 / 4 : ℝ) = T := by
    rw [← Real.rpow_add hT]
    norm_num
  have hX : 0 < T ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hT _
  calc
    T ^ (1 / 4 : ℝ) / 2 = T * (1 / (2 * T ^ (3 / 4 : ℝ))) := by
      field_simp <;> nlinarith [hquarter]
    _ ≤ _ := mul_le_mul_of_nonneg_left hgap hT.le
```
