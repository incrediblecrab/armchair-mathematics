```lean
private theorem inverse_square_budget {B t : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t) :
    (∫ r in (0 : ℝ)..t, B / (1 + r) ^ 2) ≤ B := by
  have hd (r : ℝ) (hr : 0 ≤ r) :
      HasDerivAt (fun z : ℝ => -(B / (1 + z))) (B / (1 + r) ^ 2) r := by
    have hden := (hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_id r)
    have h := ((hasDerivAt_const r B).div hden (by change 1 + r ≠ 0; linarith)).neg
    change HasDerivAt (fun z : ℝ => -(B / (1 + z)))
      (-((0 * (1 + r) - B * (0 + 1)) / (1 + r) ^ 2)) r at h
    simpa [neg_div] using h
  have hc : ContinuousOn (fun r : ℝ => B / (1 + r) ^ 2) (Icc 0 t) := by
    apply continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
    intro r hr
    exact pow_ne_zero _ (by change 1 + r ≠ 0; linarith [hr.1])
  have hi : IntervalIntegrable (fun r : ℝ => B / (1 + r) ^ 2) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le ht]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => hd r (by rw [uIcc_of_le ht] at hr; exact hr.1)) hi]
  have hnon : 0 ≤ B / (1 + t) := by positivity
  simp only [add_zero, div_one]
  linarith

private theorem enstrophy_threshold {C M ν : ℝ} (hC : 0 < C) (hM : 0 < M) (hν : 0 < ν) :
    ∃ θ > 0, ∀ y : ℝ, 0 ≤ y → y ≤ θ →
      C * (M ^ 2 * y) ^ (1 / 4 : ℝ) ≤ ν / 4 := by
  let k := ν / (4 * C)
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨k ^ 4 / M ^ 2, by positivity, ?_⟩
  intro y hy hyθ
  have hmy : M ^ 2 * y ≤ k ^ 4 := by
    simpa [mul_comm] using (le_div_iff₀ (sq_pos_of_pos hM)).mp hyθ
  have hkpow : (k ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = k := by
    rw [← Real.rpow_natCast k 4, ← Real.rpow_mul hk.le]
    norm_num
  calc
    _ ≤ C * (k ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hmy (by norm_num)) hC.le
    _ = ν / 4 := by rw [hkpow]; dsimp [k]; field_simp [hC.ne']

private theorem enstrophy_absorb {ν c d b dy : ℝ} (hν : 0 < ν) (hc : c ≤ ν / 4)
    (h : dy / 2 + ν * d ^ 2 ≤ c * d ^ 2 + b * d) :
    dy ≤ (2 / ν) * b ^ 2 := by
  have hY : b * d - (ν / 4) * d ^ 2 ≤ b ^ 2 / ν :=
    (le_div_iff₀ hν).mpr (by nlinarith only [sq_nonneg (b - (ν / 2) * d)])
  rw [show 2 / ν * b ^ 2 = 2 * (b ^ 2 / ν) by ring]
  nlinarith only [h, hY, mul_le_mul_of_nonneg_right hc (sq_nonneg d),
    mul_nonneg hν.le (sq_nonneg d)]

private theorem large_window {D L ν θ : ℝ} (hν : 0 < ν) (hθ : 0 < θ) :
    ∃ T₀ ≥ (1 : ℝ), ∀ T ≥ T₀,
      D / T < θ / 2 ∧ (2 / ν) * (L / (3 * T ^ 3)) < θ / 2 := by
  let k := θ / 2
  have hk : 0 < k := by dsimp [k]; positivity
  let R := max 1 (max (D / k) ((2 / ν * L) / k))
  have hR : 1 ≤ R := le_max_left _ _
  refine ⟨R + 1, by linarith, ?_⟩
  intro T hT
  have hRT : R < T := by linarith
  have h1 : 1 ≤ T := hR.trans hRT.le
  have hp : 0 < T := by linarith
  have hD : D / k < T :=
    ((le_max_left _ _).trans (le_max_right _ _ : max (D / k) ((2 / ν * L) / k) ≤ R)).trans_lt hRT
  have hL : (2 / ν * L) / k < T :=
    ((le_max_right _ _).trans (le_max_right _ _ : max (D / k) ((2 / ν * L) / k) ≤ R)).trans_lt hRT
  have hsq : 1 ≤ T ^ 2 := by nlinarith only [h1, sq_nonneg (T - 1)]
  have hcube : T ≤ 3 * T ^ 3 := by
    nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hsq), pow_nonneg hp.le 3]
  constructor
  · exact (div_lt_iff₀ hp).mpr (by simpa [k, mul_comm] using (div_lt_iff₀ hk).mp hD)
  · rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < 3 * T ^ 3)).mpr
    calc
      _ < T * k := (div_lt_iff₀ hk).mp hL
      _ ≤ (3 * T ^ 3) * k := mul_le_mul_of_nonneg_right hcube hk.le
      _ = _ := mul_comm _ _
```
