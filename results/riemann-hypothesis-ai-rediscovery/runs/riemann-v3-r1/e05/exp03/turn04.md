```lean
theorem robin_envelope_le_endpoints {C t K l x u : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hl : 0 < l) (hlx : l ≤ x) (hxu : x ≤ u) :
    C * Real.exp (t * x) - K * Real.log x ≤
      max (C * Real.exp (t * l) - K * Real.log l)
          (C * Real.exp (t * u) - K * Real.log u) := by
  have hx : 0 < x := hl.trans_le hlx
  let m := C * Real.exp (t * x) * t - K / x
  have tangent (y : ℝ) (hy : 0 < y) :
      C * Real.exp (t * x) - K * Real.log x + m * (y - x) ≤
        C * Real.exp (t * y) - K * Real.log y := by
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t * (y - x)))
      (mul_nonneg hC (Real.exp_pos (t * x)).le)
    have hex : C * Real.exp (t * x) * Real.exp (t * (y - x)) =
        C * Real.exp (t * y) := by
      rw [mul_assoc, ← Real.exp_add, show t * x + t * (y - x) = t * y by ring]
    rw [hex] at he
    have hg := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at hg
    have hk := mul_le_mul_of_nonneg_left hg hK
    rw [show K * (y / x - 1) = K / x * (y - x) by
      field_simp [hx.ne'] <;> ring] at hk
    dsimp only [m]
    linarith only [he, hk]
  by_cases hm : 0 ≤ m
  · apply le_trans _ (le_max_right _ _)
    linarith only [tangent u (hx.trans_le hxu), mul_nonneg hm (sub_nonneg.mpr hxu)]
  · apply le_trans _ (le_max_left _ _)
    linarith only [tangent l hl,
      mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hm) (sub_nonpos.mpr hlx)]

theorem robin_gap_between_maximizers (r : ℕ → ℝ) {a n b : ℕ} {t C K : ℝ}
    (ha : 1 < a) (han : a ≤ n) (hnb : n ≤ b) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hA : r a / (a : ℝ) ^ t = C) (hB : r b / (b : ℝ) ^ t = C)
    (hN : r n / (n : ℝ) ^ t ≤ C) :
    r n - K * Real.log (Real.log (n : ℝ)) ≤
      max (r a - K * Real.log (Real.log (a : ℝ)))
          (r b - K * Real.log (Real.log (b : ℝ))) := by
  have ha' : 1 < (a : ℝ) := by exact_mod_cast ha
  have han' : (a : ℝ) ≤ n := by exact_mod_cast han
  have hnb' : (n : ℝ) ≤ b := by exact_mod_cast hnb
  have hp (k : ℕ) (hk : 0 < k) :
      (k : ℝ) ^ t = Real.exp (t * Real.log (k : ℝ)) := by
    rw [Real.rpow_def_of_pos (show 0 < (k : ℝ) by exact_mod_cast hk), mul_comm]
  rw [hp a (by omega)] at hA
  rw [hp b (by omega)] at hB
  rw [hp n (by omega)] at hN
  have H := robin_envelope_le_endpoints (t := t) hC hK (Real.log_pos ha')
    (Real.log_le_log (by linarith) han') (Real.log_le_log (by linarith) hnb')
  rw [← (div_eq_iff (Real.exp_ne_zero _)).mp hA,
    ← (div_eq_iff (Real.exp_ne_zero _)).mp hB] at H
  exact (sub_le_sub_right ((div_le_iff₀ (Real.exp_pos _)).mp hN) _).trans H
```
