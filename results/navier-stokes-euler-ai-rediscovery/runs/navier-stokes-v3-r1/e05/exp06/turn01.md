```lean
theorem narrow_width_slope {ν ε m e d i q : ℝ}
    (hε : 0 < ε) (hm : 0 < m) (hmν : m * (4 * ν) ≤ 1)
    (he : 0 ≤ e) (hd : 0 ≤ d) (hprod : m ≤ e * d)
    (hunc : 9 * e^2 ≤ 4 * i * d) (hwidth : i ≤ (9 * ν - ε) * e)
    (hq : q ≤ ε * m / 9) :
    e / 2 - 2 * ν * d + q * Real.sqrt e ≤ -(ε * m / 9) := by
  have he' : 0 < e := by
    by_contra! h
    have hz : e = 0 := le_antisymm h he
    rw [hz, zero_mul] at hprod
    linarith
  have hcancel : 9 * e ≤ 4 * ((9 * ν - ε) * d) := by
    apply (mul_le_mul_iff_right₀ he').mp
    nlinarith only [hunc, mul_le_mul_of_nonneg_right hwidth hd]
  have hgap : e / 2 ≤ 2 * ν * d - (2 * ε / 9) * d := by
    nlinarith only [hcancel]
  have he_d : e ≤ (4 * ν) * d := by
    nlinarith only [hgap, mul_nonneg hε.le hd]
  have hme : m * e ≤ d := calc
    m * e ≤ m * ((4 * ν) * d) := mul_le_mul_of_nonneg_left he_d hm.le
    _ = (m * (4 * ν)) * d := (mul_assoc _ _ _).symm
    _ ≤ 1 * d := mul_le_mul_of_nonneg_right hmν hd
    _ = d := one_mul _
  have hmd : m ≤ d := by
    by_cases h : e ≤ 1
    · simpa only [one_mul] using hprod.trans (mul_le_mul_of_nonneg_right h hd)
    · have h' : 1 ≤ e := le_of_lt (lt_of_not_ge h)
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left h' hm.le).trans hme
  have ham : 2 * Real.sqrt e ≤ 1 + e := by
    nlinarith only [sq_nonneg (Real.sqrt e - 1), Real.sq_sqrt he]
  have hms : m * Real.sqrt e ≤ d := by
    nlinarith only [mul_le_mul_of_nonneg_left ham hm.le, hme, hmd]
  have herr : q * Real.sqrt e ≤ (ε / 9) * d := calc
    q * Real.sqrt e ≤ (ε * m / 9) * Real.sqrt e :=
      mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg _)
    _ = (ε / 9) * (m * Real.sqrt e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hms (by positivity)
  nlinarith only [hgap, herr,
    mul_le_mul_of_nonneg_left hmd (show 0 ≤ ε / 9 by positivity)]
```
