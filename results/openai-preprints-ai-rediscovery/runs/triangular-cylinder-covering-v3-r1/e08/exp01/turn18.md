```lean
private theorem corner_inv_sqrt_primitive (a b : ℝ) :
    (∫ t : ℝ in a..b, 1 / Real.sqrt t) = 2 * (Real.sqrt b - Real.sqrt a) := by
  have he (t : ℝ) : 1 / Real.sqrt t = t ^ (-(1/2 : ℝ)) := by
    rcases le_or_gt 0 t with h | h
    · rw [Real.rpow_neg h, ← Real.sqrt_eq_rpow, one_div]
    · have h₁ : Real.cos (Real.pi * (-(1/2 : ℝ))) = 0 := by
        rw [show Real.pi * (-(1/2 : ℝ)) = -(Real.pi/2) by ring,
          Real.cos_neg, Real.cos_pi_div_two]
      have h₂ : Real.cos ((-(1/2 : ℝ)) * Real.pi) = 0 := by rwa [mul_comm]
      rw [Real.sqrt_eq_zero_of_nonpos h.le, Real.rpow_def_of_neg h]
      simp [h₁,h₂]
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
  field_simp
  <;> ring

theorem corner_small_window_speed_price (g v L R w z : ℝ)
    (hg : 0 < g) (hv : 0 < v) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (hspeed : g ≤ Real.sqrt 2 * v)
    (hL : Real.pi*v*L ≤ 8*Real.sqrt w) (hR : Real.pi*v*R ≤ 8*Real.sqrt z)
    (hbudget : 8*Real.sqrt 2*(Real.sqrt w + Real.sqrt z) ≤ Real.pi*g) :
    L + R ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left hspeed Real.pi_pos.le
  have ht := mul_le_mul_of_nonneg_left (add_le_add hL hR) (Real.sqrt_nonneg 2)
  have hp : 0 < Real.pi * v * Real.sqrt 2 := by positivity
  apply (le_of_mul_le_mul_right _ hp : _ ≤ _)
  linarith only [ht,hbudget,h]
```
