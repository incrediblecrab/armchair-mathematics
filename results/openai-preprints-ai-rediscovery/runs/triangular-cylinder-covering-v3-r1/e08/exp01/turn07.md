```lean
open scoped ENNReal

theorem corner_fiber_debit (L : ℝ) (hL : 0 ≤ L) :
    (volume (Icc 0 L ∩ Icc 0 (1/2 : ℝ)) +
      volume (Icc 0 L ∩ Icc (L-1/2) L)).toReal + max (1-2*L) 0 = 1 := by
  have h₁ : Icc 0 L ∩ Icc 0 (1/2 : ℝ) = Icc 0 (min L (1/2)) := by
    ext x
    simp only [mem_inter_iff, mem_Icc, le_min_iff]
    tauto
  have h₂ : Icc 0 L ∩ Icc (L-1/2) L = Icc (max 0 (L-1/2)) L := by
    ext x
    simp only [mem_inter_iff, mem_Icc, max_le_iff]
    tauto
  rw [h₁, h₂, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_add (by simp) (by simp)]
  have hp : 0 ≤ min L (1/2 : ℝ) := le_min hL (by norm_num)
  have hq : max 0 (L-1/2) ≤ L := max_le hL (by linarith)
  rw [sub_zero, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal (sub_nonneg.mpr hq)]
  rcases le_total L (1/2) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith : L-1/2 ≤ 0),
      max_eq_left (by linarith : 0 ≤ 1-2*L)]
    ring
  · rw [min_eq_right h, max_eq_right (by linarith : 0 ≤ L-1/2),
      max_eq_right (by linarith : 1-2*L ≤ 0)]
    ring

theorem corner_debit_balance (g b o : ℝ) (hb : 0 ≤ b) (ho : 0 ≤ o)
    (hcover : 1 ≤ g+b+o) :
    1 + |g-1| + 2*min (b+o) (g+b+o-1) = g + 2*b + 2*o := by
  rcases le_total 1 g with h | h
  · rw [abs_of_nonneg (by linarith : 0 ≤ g-1), min_eq_left (by linarith)]
    ring
  · rw [abs_of_nonpos (by linarith : g-1 ≤ 0), min_eq_right (by linarith)]
    ring
```

