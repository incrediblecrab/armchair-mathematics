```lean
theorem strain_middle_identity {a b c : ℝ} (htr : a + b + c = 0) :
    -4 * (a * b * c) = 2 * b * (a^2 + b^2 + c^2) - 4 * b^3 := by
  have hc : c = -(a + b) := by linarith
  rw [hc]
  ring

theorem strain_middle_bound {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (htr : a + b + c = 0) :
    -4 * (a * b * c) ≤
      2 * max b 0 * (a^2 + b^2 + c^2) - 4 * (max b 0)^3 := by
  rcases le_total 0 b with hb | hb
  · rw [max_eq_left hb, strain_middle_identity htr]
  · have hab' : 0 ≤ a * b := mul_nonneg_of_nonpos_of_nonpos (hab.trans hb) hb
    have hc : 0 ≤ c := by linarith
    rw [max_eq_right hb]
    nlinarith only [mul_nonneg hab' hc]
```
