```lean
private theorem turnover_mvt {F D : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hF : ContinuousOn F (Icc a b))
    (hD : ∀ s ∈ Ioo a b, HasDerivAt F (D s) s) :
    ∃ s ∈ Ioo a b, F b - F a = D s * (b - a) := by
  have hd : DifferentiableOn ℝ F (Ioo a b) :=
    fun s hs => (hD s hs).differentiableAt.differentiableWithinAt
  obtain ⟨s, hs, he⟩ := exists_deriv_eq_slope F hab hF hd
  rw [(hD s hs).deriv] at he
  exact ⟨s, hs, ((eq_div_iff (sub_pos.mpr hab).ne').mp he).symm⟩

private theorem turnover_energy_step {E Y : ℝ → ℝ} {a b r R S D L : ℝ}
    (hab : a < b) (hr : 0 < r) (hR : 0 < R) (hD : 0 ≤ D)
    (ht : b - a ≤ L * r ^ 2 / R)
    (hE : ContinuousOn E (Icc a b))
    (hE' : ∀ s ∈ Ioo a b, HasDerivAt E (-2 * Y s) s)
    (hY : ∀ s ∈ Ioo a b, Y s ≤ D * R ^ 2 / r)
    (hstart : E a = r * R ^ 2) (hend : E b = (r / 2) * S ^ 2) :
    2 * R ^ 2 - 2 * (2 * D * L) * R ≤ S ^ 2 := by
  obtain ⟨s, hs, he⟩ := turnover_mvt hab hE hE'
  rw [hstart, hend] at he
  have hm : Y s * (b - a) ≤ D * L * R * r := calc
    Y s * (b - a) ≤ (D * R ^ 2 / r) * (b - a) :=
      mul_le_mul_of_nonneg_right (hY s hs) (sub_nonneg.mpr hab.le)
    _ ≤ (D * R ^ 2 / r) * (L * r ^ 2 / R) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = D * L * R * r := by field_simp <;> ring
  apply (mul_le_mul_right hr).mp
  nlinarith only [he, hm]

private theorem turnover_circulation_step {G K : ℝ → ℝ} {a b r R L H B : ℝ}
    (hab : a < b) (hr : 0 < r) (hR : 0 < R) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (ht : b - a ≤ L * r ^ 2 / R)
    (hG : ContinuousOn G (Icc a b))
    (hG' : ∀ s ∈ Ioo a b, HasDerivAt G (K s) s)
    (hKelvin : ∀ s ∈ Ioo a b, |K s| ≤ (H * r) * (B * R / r ^ 3)) :
    |G b - G a| ≤ H * B * L := by
  obtain ⟨s, hs, he⟩ := turnover_mvt hab hG hG'
  calc
    |G b - G a| = |K s| * (b - a) := by
      rw [he, abs_mul, abs_of_pos (sub_pos.mpr hab)]
    _ ≤ ((H * r) * (B * R / r ^ 3)) * (b - a) :=
      mul_le_mul_of_nonneg_right (hKelvin s hs) (sub_nonneg.mpr hab.le)
    _ ≤ ((H * r) * (B * R / r ^ 3)) * (L * r ^ 2 / R) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = H * B * L := by field_simp <;> ring
```
