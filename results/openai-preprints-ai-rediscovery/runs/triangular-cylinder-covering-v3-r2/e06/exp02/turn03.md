```lean
private theorem repair_mass_tangent (f s : ℝ) (hf : 0 ≤ f) (hs : 0 ≤ s) :
    3*f - 2*f*Real.sqrt f ≤ (3-3*s)*f + s^3 := by
  have he : (3-3*s)*f + s^3 - (3*f - 2*f*Real.sqrt f) =
      (Real.sqrt f-s)^2*(2*Real.sqrt f+s) := by
    conv_lhs => rw [← Real.sq_sqrt hf]
    simp only [Real.sqrt_sq (Real.sqrt_nonneg f)]
    ring
  have hn : 0 ≤ (Real.sqrt f-s)^2*(2*Real.sqrt f+s) :=
    mul_nonneg (sq_nonneg _) (by linarith [Real.sqrt_nonneg f])
  linarith only [he, hn]

theorem repair_dominant_triangle_cut (R A B C x y z : ℝ)
    (hR : 0 ≤ R) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : R*x ≤ A) (hb : R*y ≤ B) (hc : R*z ≤ C)
    (hm : 1 ≤ (3*x-2*x*Real.sqrt x) + (3*y-2*y*Real.sqrt y) +
      (3*z-2*z*Real.sqrt z)) :
    3011*R ≤ 4800*(A+B+C) + 4200*(A+B) := by
  have h₁ := repair_mass_tangent x (1/4) hx (by norm_num)
  have h₂ := repair_mass_tangent y (1/4) hy (by norm_num)
  have h₃ := repair_mass_tangent z (3/5) hz (by norm_num)
  have ht : (3011 : ℝ) ≤ 9000*x + 9000*y + 4800*z := by
    linarith only [h₁,h₂,h₃,hm]
  have hw := mul_le_mul_of_nonneg_left ht hR
  nlinarith only [hw,ha,hb,hc]

theorem repair_dominant_triangle_half (R A B C : ℝ)
    (cut : 3011*R ≤ 4800*(A+B+C) + 4200*(A+B))
    (dominant : 1489*(A+B) ≤ 611*C) : R/2 ≤ A+B+C := by
  linarith only [cut,dominant]

theorem repair_oblique_gap_margin (R A B C : ℝ)
    (cut : 3011*R ≤ 4800*(A+B+C) + 4200*(A+B))
    (trim : A+B ≤ 1/2) (square : 6/Real.sqrt 14 ≤ C) :
    (3011/5800)*R ≤ A+B+C := by
  have hp := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 14)
  have hq : Real.sqrt 14 ≤ 15/4 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14),
      sq_nonneg (Real.sqrt 14 - 15/4)]
  have he : (8/5 : ℝ) ≤ 6/Real.sqrt 14 := by
    apply (le_div_iff₀ hp).mpr
    linarith only [hq]
  linarith only [cut,trim,square,he]
```
