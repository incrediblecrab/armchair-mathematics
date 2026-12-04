```lean
open Set MeasureTheory

theorem band_feedback_remainder {a b c W R S H G N : ℝ}
    (hN : 0 < N) (hW : 0 ≤ W) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hH : 0 ≤ H) (hfreq : N * H ≤ G)
    (ha : |a| ≤ W * R * H) (hb : |b| ≤ W * R * H)
    (hc : |c| ≤ S * H ^ 2) :
    |a + b + c| ≤ 2 / N * W * R * G + S / N ^ 2 * G ^ 2 := by
  have h : H ≤ G / N := (le_div_iff₀ hN).2 (by linarith only [hfreq])
  have hs : H ^ 2 ≤ (G / N) ^ 2 := pow_le_pow_left₀ hH h 2
  calc
    |a + b + c| ≤ |a| + |b| + |c| :=
      (abs_add_le ..).trans (add_le_add (abs_add_le a b) (le_refl |c|))
    _ ≤ W * R * H + W * R * H + S * H ^ 2 := add_le_add (add_le_add ha hb) hc
    _ ≤ W * R * (G / N) + W * R * (G / N) + S * (G / N) ^ 2 :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left h (mul_nonneg hW hR))
        (mul_le_mul_of_nonneg_left h (mul_nonneg hW hR)))
        (mul_le_mul_of_nonneg_left hs hS)
    _ = _ := by ring

-- e = half the discarded energy; D = squared gradient norm.
-- L is the force-tail pairing, not part of the bandwidth error R.
theorem band_feedback_interval {a b k ν : ℝ} (hab : a ≤ b)
    {F e e' D L R M : ℝ → ℝ}
    (he : ∀ t ∈ uIcc a b, HasDerivAt e (e' t) t)
    (hi : IntervalIntegrable e' volume a b) (hD : IntervalIntegrable D volume a b)
    (hL : IntervalIntegrable L volume a b) (hR : IntervalIntegrable R volume a b)
    (hM : IntervalIntegrable M volume a b)
    (hbal : ∀ t ∈ uIcc a b,
      F t = -k * e' t + (-k * ν) * D t + k * L t + R t)
    (hbound : ∀ t ∈ Ioc a b, |R t| ≤ M t) :
    ∃ E : ℝ, (∫ t in a..b, F t) =
        -k * (e b - e a) - k * ν * (∫ t in a..b, D t) +
          k * (∫ t in a..b, L t) + E ∧
      |E| ≤ ∫ t in a..b, M t := by
  refine ⟨∫ t in a..b, R t, ?_, ?_⟩
  · have h₁ := hi.const_mul (-k)
    have h₂ := hD.const_mul (-k * ν)
    have h₃ := hL.const_mul k
    calc
      (∫ t in a..b, F t) =
          ∫ t in a..b, -k * e' t + (-k * ν) * D t + k * L t + R t :=
        intervalIntegral.integral_congr hbal
      _ = _ := by
        rw [intervalIntegral.integral_add ((h₁.add h₂).add h₃) hR,
          intervalIntegral.integral_add (h₁.add h₂) h₃,
          intervalIntegral.integral_add h₁ h₂]
        simp only [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt he hi]
        ring
  · simpa only [Real.norm_eq_abs] using
      (intervalIntegral.norm_integral_le_of_norm_le (f := R) hab
        (Filter.Eventually.of_forall fun t ht => by
          simpa only [Real.norm_eq_abs] using hbound t ht) hM)
```
