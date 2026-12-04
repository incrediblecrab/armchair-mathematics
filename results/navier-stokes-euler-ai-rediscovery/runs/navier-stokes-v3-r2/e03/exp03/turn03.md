```lean
private theorem strain_integrated_log_rate {Y D L B : ℝ → ℝ} {s t : ℝ}
    (hst : s ≤ t)
    (h : ∀ r ∈ Icc s t, HasDerivAt Y (D r) r ∧ 0 ≤ Y r ∧
      0 ≤ L r ∧ 0 ≤ B r ∧ D r ≤ 2 * L r * Y r + B r)
    (hD : IntervalIntegrable (fun r => D r / (1 + Y r)) volume s t)
    (hL : IntervalIntegrable L volume s t)
    (hB : IntervalIntegrable B volume s t) :
    Real.log (1 + Y t) - Real.log (1 + Y s) ≤
      2 * (∫ r in s..t, L r) + ∫ r in s..t, B r := by
  have hd (r : ℝ) (hr : r ∈ uIcc s t) :
      HasDerivAt (fun x => Real.log (1 + Y x)) (D r / (1 + Y r)) r := by
    rw [uIcc_of_le hst] at hr
    obtain ⟨hdr, hyr, _⟩ := h r hr
    have hp : 0 < 1 + Y r := by linarith
    have h₁ : HasDerivAt (fun x => 1 + Y x) (D r) r := by
      simpa using hdr.const_add (1 : ℝ)
    simpa [div_eq_mul_inv, mul_comm] using h₁.log hp.ne'
  have hm : (∫ r in s..t, D r / (1 + Y r)) ≤
      ∫ r in s..t, (L r + L r) + B r := by
    apply intervalIntegral.integral_mono_on hst hD ((hL.add hL).add hB)
    intro r hr
    obtain ⟨_, hy, hl, hb, hrate⟩ := h r hr
    apply (div_le_iff₀ (show 0 < 1 + Y r by linarith)).2
    nlinarith [mul_nonneg hy hb]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hD,
    intervalIntegral.integral_add (hL.add hL) hB,
    intervalIntegral.integral_add hL hL] at hm
  linarith

private theorem strain_log_budget_at_breakdown {s t T C Ys Yt IL IB : ℝ}
    (hst : s ≤ t) (htT : t < T) (hC : 0 < C) (hY : 0 ≤ Yt)
    (hinv : ((1 + Yt) ^ 2)⁻¹ ≤ 2 * C * (T - t))
    (hrate : Real.log (1 + Yt) - Real.log (1 + Ys) ≤ 2 * IL + IB) :
    Real.log ((T - s) / (T - t)) / 4 -
      (Real.log (2 * C * (T - s)) / 4 + Real.log (1 + Ys) / 2 + IB / 2) ≤ IL := by
  have ht : 0 < T - t := sub_pos.mpr htT
  have hs : 0 < T - s := sub_pos.mpr (hst.trans_lt htT)
  have hc : 0 < 2 * C := by positivity
  have h₁ : 0 < 1 + Yt := by linarith
  have hh := (Real.log_le_log_iff (by positivity) (by positivity)).mpr hinv
  rw [Real.log_inv, Real.log_pow, Real.log_mul hc.ne' ht.ne'] at hh
  rw [Real.log_div hs.ne' ht.ne', Real.log_mul hc.ne' hs.ne']
  norm_num at hh
  linarith
```
