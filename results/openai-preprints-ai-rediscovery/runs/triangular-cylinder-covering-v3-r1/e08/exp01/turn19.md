```lean
private theorem corner_inv_sqrt_primitive (a b : ℝ) :
    (∫ t : ℝ in a..b, 1 / Real.sqrt t) = 2 * (Real.sqrt b - Real.sqrt a) := by
  have he (t : ℝ) : 1 / Real.sqrt t = t ^ (-(1/2 : ℝ)) := by
    rcases le_or_gt 0 t with h | h
    · rw [Real.rpow_neg h, ← Real.sqrt_eq_rpow, one_div]
    · have hcos : Real.cos ((2 : ℝ)⁻¹ * Real.pi) = 0 := by
        rw [show (2 : ℝ)⁻¹ * Real.pi = Real.pi / 2 by ring, Real.cos_pi_div_two]
      rw [Real.sqrt_eq_zero_of_nonpos h.le, Real.rpow_def_of_neg h]
      simp [hcos]
  simp_rw [he]
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1/2 : ℝ))),
    show -(1/2 : ℝ)+1 = 1/2 by ring, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  ring

theorem corner_left_ball_mixture_exact (A d : ℝ) (hd : 0 < d) :
    8 * (∫ c : ℝ in (1/4)..(3/8), 1 / Real.sqrt (A + 2*d*(3/8-c))) =
      8 * (Real.sqrt (A+d/4) - Real.sqrt A) / d := by
  have he (c : ℝ) : A + 2*d*(3/8-c) = (-2*d)*c+(A+3*d/4) := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_comp_mul_add (fun t : ℝ => 1 / Real.sqrt t)
    (show -2*d ≠ 0 by linarith) (A+3*d/4), smul_eq_mul,
    show (-2*d)*(1/4)+(A+3*d/4) = A+d/4 by ring,
    show (-2*d)*(3/8)+(A+3*d/4) = A by ring, corner_inv_sqrt_primitive]
  field_simp <;> ring

theorem corner_aggregate_weighted_stability
    (D E R a b p q r : ℝ) (hD : D ≤ 1/42)
    (hE : E ≤ 3*D) (hround : 4*(a+b) ≤ D+2*E)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hpq : q ≤ p) (hpr : r ≤ p) (hs : p+q+r = 1+a-b)
    (hcoll : (2/3 : ℝ)*p*(q+r) ≤ a)
    (hR : R ≤ E+2*((1-p)+q+r)) :
    3/4 ≤ p ∧ 2*R ≤ 27*D := by
  have ha' : a ≤ 1/24 := by linarith
  have hb' : b ≤ 1/8 := by linarith
  have hp₀ : 7/24 ≤ p := by linarith
  have hl₀ := mul_nonneg (sub_nonneg.mpr hp₀) (add_nonneg hq hr)
  have hp₁ : 1/2 ≤ p := by linarith
  have hl₁ := mul_nonneg (sub_nonneg.mpr hp₁) (add_nonneg hq hr)
  have hp₂ : 3/4 ≤ p := by linarith
  have hl₂ := mul_nonneg (sub_nonneg.mpr hp₂) (add_nonneg hq hr)
  exact ⟨hp₂, by linarith⟩
```
