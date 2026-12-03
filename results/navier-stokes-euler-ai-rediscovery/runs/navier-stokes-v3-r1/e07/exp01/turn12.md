```lean
open MeasureTheory Filter
open scoped Topology

theorem local_cube_convergence {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (d : ℕ → α → ℝ) (hd : ∀ n x, 0 ≤ d n x)
    (h₂ : ∀ n, Integrable (fun x => d n x ^ 2) μ)
    (hp : ∀ n, Integrable (fun x => d n x ^ (10/3 : ℝ)) μ)
    (hlim : Tendsto (fun n => ∫ x, d n x ^ 2 ∂μ) atTop (𝓝 0))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ n, (∫ x, d n x ^ (10/3 : ℝ) ∂μ) ≤ M)
    (hm : ∀ n, AEStronglyMeasurable (d n) μ) :
    Tendsto (fun n => ∫ x, d n x ^ 3 ∂μ) atTop (𝓝 0) := by
  have split_bound (n : ℕ) (k : ℝ) (hk : 0 < k) (x : α) :
      d n x ^ 3 ≤ k^3 * d n x ^ 2 + k⁻¹ * d n x ^ (10/3 : ℝ) := by
    let a := d n x
    have ha : 0 ≤ a := hd n x
    change a^3 ≤ k^3 * a^2 + k⁻¹ * a^(10/3 : ℝ)
    by_cases h : a ≤ k^3
    · nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg a),
        mul_nonneg (inv_nonneg.mpr hk.le) (Real.rpow_nonneg ha (10/3 : ℝ))]
    · have hroot : k ≤ a^(1/3 : ℝ) := calc
        k = (k^(3 : ℝ))^(1/3 : ℝ) := by
          rw [← Real.rpow_mul hk.le]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity)
          (by simpa only [Real.rpow_ofNat] using le_of_not_ge h) (by norm_num)
      have hpow : a^(10/3 : ℝ) = a^(1/3 : ℝ) * a^3 := by
        rw [show (10/3 : ℝ) = 1/3 + 3 by norm_num,
          Real.rpow_add_of_nonneg ha (by norm_num) (by norm_num), Real.rpow_ofNat]
      have hmul := mul_le_mul_of_nonneg_right hroot (pow_nonneg ha 3)
      have hlead : a^3 ≤ a^(10/3 : ℝ) / k := by
        apply (le_div_iff₀ hk).2
        rw [hpow, mul_comm (a^3) k]
        exact hmul
      linarith only [show a^3 ≤ k⁻¹ * a^(10/3 : ℝ) by
                       simpa only [div_eq_inv_mul] using hlead,
                     mul_nonneg (pow_nonneg hk.le 3) (sq_nonneg a)]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let k := 1 + 2*M/ε
  have hk : 0 < k := by dsimp [k]; positivity
  have hkM : k⁻¹ * M < ε/2 := by
    rw [← div_eq_inv_mul, div_lt_iff₀ hk]
    dsimp [k]
    field_simp [hε.ne']
    nlinarith
  have hl : Tendsto (fun n => k^3 * ∫ x, d n x ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul (k^3)
  filter_upwards [hl.eventually_lt_const (half_pos hε)] with n hn
  have H₂ : Integrable (fun x => k^3 * d n x^2) μ := (h₂ n).const_mul _
  have Hp : Integrable (fun x => k⁻¹ * d n x^(10/3 : ℝ)) μ := (hp n).const_mul _
  have H : Integrable (fun x => k^3 * d n x^2 + k⁻¹ * d n x^(10/3 : ℝ)) μ :=
    H₂.add Hp
  have hi : Integrable (fun x => d n x^3) μ := H.mono' ((hm n).pow 3)
    (Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hd n x) 3)] using
        split_bound n k hk x)
  have he := integral_mono hi H (split_bound n k hk)
  rw [integral_add H₂ Hp, integral_const_mul, integral_const_mul] at he
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x => pow_nonneg (hd n x) 3)]
  linarith only [he, hn, hkM, mul_le_mul_of_nonneg_left (hbound n) (inv_nonneg.mpr hk.le)]
```
