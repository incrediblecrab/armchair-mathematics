```lean
namespace AncientAxis

theorem ancestor_volume_budget {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] {S : Set Y} (hS : MeasurableSet S)
    {D : Y → ℝ} {d L R σ E V : ℝ} (hL : d < L)
    (hD : Integrable (fun x => D x ^ 2) μ)
    (hact : (∫ x, D x ^ 2 ∂μ) ≤ E * (R - σ) ^ 2)
    (hexit : ∀ x ∉ S, L - d ≤ D x)
    (htube : μ.real S ≤ V) :
    μ.real univ ≤ E * (R - σ) ^ 2 / (L - d) ^ 2 + V := by
  classical
  let k := ((L - d) ^ 2)⁻¹
  have hpos : 0 < (L - d) ^ 2 := sq_pos_of_pos (sub_pos.mpr hL)
  have hk : 0 ≤ k := inv_nonneg.mpr hpos.le
  let f := S.indicator (fun _ : Y => (1 : ℝ))
  have hf : Integrable f μ := (integrable_const (1 : ℝ)).indicator hS
  have hmaj (x : Y) : (1 : ℝ) ≤ k * D x ^ 2 + f x := by
    by_cases hx : x ∈ S
    · simp only [f, indicator_of_mem hx]
      linarith only [mul_nonneg hk (sq_nonneg (D x))]
    · simp only [f, indicator_of_notMem hx, add_zero]
      have hsq := pow_le_pow_left₀ (sub_pos.mpr hL).le (hexit x hx) 2
      have h := (le_div_iff₀ hpos).2 (by simpa using hsq : 1 * (L - d) ^ 2 ≤ D x ^ 2)
      simpa only [k, div_eq_mul_inv, mul_comm] using h
  have hi := integral_mono (μ := μ) (integrable_const (1 : ℝ))
    ((hD.const_mul k).add hf) hmaj
  change (∫ _x : Y, (1 : ℝ) ∂μ) ≤ ∫ x, k * D x ^ 2 + f x ∂μ at hi
  have hfi : (∫ x, f x ∂μ) = μ.real S := by
    simp [f, integral_indicator hS]
  rw [integral_add (hD.const_mul k) hf, integral_const_mul, hfi] at hi
  simp only [integral_const, smul_eq_mul, mul_one] at hi
  calc
    μ.real univ ≤ k * (∫ x, D x ^ 2 ∂μ) + μ.real S := hi
    _ ≤ k * (E * (R - σ) ^ 2) + V :=
      add_le_add (mul_le_mul_of_nonneg_left hact hk) htube
    _ = _ := by simp only [k, div_eq_mul_inv]; ring

theorem mass_zero_of_ancestor_bounds {m d σ E C : ℝ}
    (hm : 0 ≤ m) (hd : 0 ≤ d) (hσ : 0 ≤ σ) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (h : ∀ R > σ, ∀ L > d,
      m ≤ E * (R - σ) ^ 2 / (L - d) ^ 2 + C * L / R ^ 2) :
    m = 0 := by
  apply le_antisymm _ hm
  by_contra! hpos
  obtain ⟨q, hq⟩ := exists_gt (max (max 1 σ) ((E + C * (d + 1)) / m))
  have hq' := (le_max_left _ _).trans_lt hq
  have hq1 : 1 < q := (le_max_left _ _).trans_lt hq'
  have hqσ : σ < q := (le_max_right _ _).trans_lt hq'
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hlarge : E + C * (d + 1) < q * m :=
    (div_lt_iff₀ hpos).mp ((le_max_right _ _).trans_lt hq)
  have hq2 : q ≤ q ^ 2 := by
    nlinarith only [mul_nonneg hq0.le (sub_nonneg.mpr hq1.le)]
  have hq3 : q ≤ q ^ 3 := by
    nlinarith only [hq2, mul_le_mul_of_nonneg_left hq2 hq0.le]
  have hq4 : 1 ≤ q ^ 4 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hq1.le 4
  have hR : σ < q ^ 3 := hqσ.trans_le hq3
  have hL : d < d + q ^ 4 := lt_add_of_pos_right _ (pow_pos hq0 4)
  have hb := h (q ^ 3) hR (d + q ^ 4) hL
  rw [show d + q ^ 4 - d = q ^ 4 by ring] at hb
  have hs : (q ^ 3 - σ) ^ 2 ≤ (q ^ 3) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hR.le) (sub_le_self _ hσ) 2
  have hlen : d + q ^ 4 ≤ (d + 1) * q ^ 4 := by
    nlinarith only [mul_nonneg hd (sub_nonneg.mpr hq4)]
  have hbound : m ≤ (E + C * (d + 1)) / q ^ 2 := calc
    m ≤ _ := hb
    _ ≤ E * (q ^ 3) ^ 2 / (q ^ 4) ^ 2 +
        C * ((d + 1) * q ^ 4) / (q ^ 3) ^ 2 :=
      add_le_add
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hE) (sq_nonneg _))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlen hC) (sq_nonneg _))
    _ = _ := by field_simp [hq0.ne'] <;> ring
  have hend := (le_div_iff₀ (sq_pos_of_pos hq0)).mp hbound
  linarith only [hend, hlarge, mul_le_mul_of_nonneg_left hq2 hm]

end AncientAxis
```
