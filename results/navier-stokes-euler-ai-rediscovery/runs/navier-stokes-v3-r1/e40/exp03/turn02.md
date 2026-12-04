```lean
-- T u v z = ⟨(u · ∇)v, z⟩ on the torus. θ = 0 is the heat
-- response, θ = 1 includes the quadratic high-high feedback.
theorem band_feedback_algebra {V : Type*} (T : V → V → V → ℝ)
    (skew : ∀ u v z, T u v z = -T u z v) (w q r : V) (k θ : ℝ) :
    -(k * (T w q w + T q w w + θ * T q q w) +
        (T w q r + T q w r + θ * T q q r)) =
      k * (T w w q + θ * T q w q) +
        (T w r q + T q r w + θ * T q r q) := by
  have hz : T q w w = 0 := by linarith only [skew q w w]
  rw [skew w q w, hz, skew q q w, skew w q r, skew q w r, skew q q r]
  ring

-- H = ‖q‖₂, G = ‖∇q‖₂, W = ‖w‖∞, R = ‖∇r‖₂, S = ‖∇r‖∞.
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
      (abs_add_le ..).trans (add_le_add_right (abs_add_le a b) _)
    _ ≤ W * R * H + W * R * H + S * H ^ 2 := add_le_add (add_le_add ha hb) hc
    _ ≤ W * R * (G / N) + W * R * (G / N) + S * (G / N) ^ 2 :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left h (mul_nonneg hW hR))
        (mul_le_mul_of_nonneg_left h (mul_nonneg hW hR)))
        (mul_le_mul_of_nonneg_left hs hS)
    _ = _ := by ring

#check intervalIntegral.integral_eq_sub_of_hasDerivAt
#check intervalIntegral.integral_congr
#check intervalIntegral.integral_add
#check intervalIntegral.integral_const_mul
#check intervalIntegral.norm_integral_le_of_norm_le
```
