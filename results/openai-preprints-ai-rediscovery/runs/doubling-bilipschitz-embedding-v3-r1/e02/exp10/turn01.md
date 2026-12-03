```lean
theorem weighted_residual_identity
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (v u : E) (w z : ι → ℝ)
    (hw : ∑ i, (w i)^2 = 1) (hz : ∑ i, (z i)^2 = 1) :
    (∑ i, ‖w i • v - z i • u‖^2) =
      ‖v - u‖^2 + (∑ i, (w i - z i)^2) * inner ℝ v u := by
  have term (i : ι) :
      ‖w i • v - z i • u‖^2 =
        (w i)^2 * (‖v‖^2 - inner ℝ v u) +
        (z i)^2 * (‖u‖^2 - inner ℝ v u) +
        (w i - z i)^2 * inner ℝ v u := by
    simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, real_inner_smul_right]
    ring
  simp_rw [term]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [← Finset.sum_mul, hw, hz, one_mul, norm_sub_sq_real]
  ring

theorem weighted_residual_charge
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (v u : E) (w z : ι → ℝ) (t p d : ℝ)
    (ht : 0 < t) (hp : 0 ≤ p)
    (hv : ‖v‖ ≤ t/8) (hu : ‖u‖ ≤ t/8)
    (hw : ∑ i, (w i)^2 = 1) (hz : ∑ i, (z i)^2 = 1)
    (hlip : ∑ i, (w i - z i)^2 ≤ (4*p/t)^2)
    (horth : d^2 = p^2 + ‖v - u‖^2) :
    3*p^2/4 ≤ d^2 - ∑ i, ‖w i • v - z i • u‖^2 ∧
    d^2 - ∑ i, ‖w i • v - z i • u‖^2 ≤ 5*p^2/4 := by
  rw [weighted_residual_identity v u w z hw hz, horth]
  have hi : |inner ℝ v u| ≤ (t/8)*(t/8) :=
    (abs_real_inner_le_norm v u).trans
      (mul_le_mul hv hu (norm_nonneg u) (by positivity))
  have hs : 0 ≤ ∑ i, (w i - z i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := mul_le_mul hlip hi (abs_nonneg _) (sq_nonneg _)
  rw [← abs_of_nonneg hs, ← abs_mul] at h
  have hc : (4*p/t)^2 * (t/8*(t/8)) = p^2/4 := by
    field_simp
    <;> ring
  rw [hc, abs_le] at h
  constructor <;> linarith [h.1, h.2]
```
