```lean
theorem radius_seven_packet_certificate
    {K H A W R δ : ℝ} (hK : 7200 ≤ K) (hH : 1 ≤ H)
    (hA : |A| ≤ 3 / (2*K))
    (hW : (8*K*W)^5 = (17/16 : ℝ)^5 * (1 - Real.exp (-10*H)))
    (hR₀ : 0 ≤ R) (hR : R * Real.sqrt 32 ≤ A^2 * 4 * 48)
    (hδ₀ : 0 ≤ δ) (hδ : δ * Real.sqrt 7 ≤ 4 * R) :
    ⌈(8*K*W)^5⌉₊ = 2 ∧
      8*K*2^⌈(8*K*W)^5⌉₊*δ ≤ (96/125 : ℝ) := by
  have hK' : 0 < K := by linarith
  have he₁ : (11 : ℝ) ≤ Real.exp (10*H) :=
    (by linarith : (11 : ℝ) ≤ 10*H+1).trans (Real.add_one_le_exp _)
  have he₂ : Real.exp (-10*H) ≤ (1/11 : ℝ) := by
    rw [show -10*H = -(10*H) by ring, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he₁
  have hlo : 1 < (8*K*W)^5 := by rw [hW]; linarith only [he₂]
  have hhi : (8*K*W)^5 ≤ 2 := by rw [hW]; linarith only [Real.exp_pos (-10*H)]
  have hm : ⌈(8*K*W)^5⌉₊ = 2 := by
    have hu : ⌈(8*K*W)^5⌉₊ ≤ 2 := Nat.ceil_le.mpr (by simpa using hhi)
    have hl : ¬ ⌈(8*K*W)^5⌉₊ ≤ 1 := by
      intro h
      have hh := Nat.ceil_le.mp h
      norm_num at hh
      linarith only [hh, hlo]
    omega
  have hAK : |A*K| ≤ (3/2 : ℝ) := by
    rw [abs_mul, abs_of_pos hK']
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*K)).mp hA]
  have hsq := pow_le_pow_left₀ (abs_nonneg (A*K)) hAK 2
  rw [sq_abs] at hsq
  have h₃₂ : (5 : ℝ) ≤ Real.sqrt 32 := calc
    _ = Real.sqrt 25 := by norm_num
    _ ≤ _ := Real.sqrt_le_sqrt (by norm_num)
  have h₇ : (2 : ℝ) ≤ Real.sqrt 7 := calc
    _ = Real.sqrt 4 := by norm_num
    _ ≤ _ := Real.sqrt_le_sqrt (by norm_num)
  have hr := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left h₃₂ hR₀).trans hR) (sq_nonneg K)
  have hd := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left h₇ hδ₀).trans hδ) (sq_nonneg K)
  have hscaled : (32*K*δ)*K ≤ (96/125 : ℝ)*K := by
    nlinarith only [hsq, hr, hd, hK]
  refine ⟨hm, ?_⟩
  rw [hm, show (8*K*2^(2 : ℕ))*δ = 32*K*δ by ring]
  exact le_of_not_gt fun h => (not_lt_of_ge hscaled) (mul_lt_mul_of_pos_right h hK')
```
