```lean
open MeasureTheory Set

theorem cutoff_gamma_scaled {s b : ℝ} (hs : 0 < s) (hb : 0 < b) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-(b * t)) * t ^ (s - 1)) =
      b ^ (-s) * Real.Gamma s := by
  let g : ℝ → ℝ := fun y => Real.exp (-y) * y ^ (s - 1)
  have he (t : ℝ) (ht : 0 < t) :
      Real.exp (-(b*t)) * t ^ (s-1) = b ^ (1-s) * g (b*t) := by
    dsimp only [g]
    rw [Real.mul_rpow hb.le ht.le]
    have hcancel : b ^ (1-s) * b ^ (s-1) = 1 := by
      rw [← Real.rpow_add hb, show 1-s+(s-1) = 0 by ring, Real.rpow_zero]
    calc
      _ = (b ^ (1-s) * b ^ (s-1)) * (Real.exp (-(b*t)) * t ^ (s-1)) := by rw [hcancel, one_mul]
      _ = _ := by ring
  have hlast : b ^ (1-s) * b⁻¹ = b ^ (-s) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hb, show 1-s+(-1) = -s by ring]
  calc
    _ = ∫ t in Ioi (0 : ℝ), b ^ (1-s) * g (b*t) :=
      setIntegral_congr_fun measurableSet_Ioi (fun t ht => he t ht)
    _ = b ^ (1-s) * (∫ t in Ioi (0 : ℝ), g (b*t)) := integral_const_mul _ _
    _ = b ^ (1-s) * (b⁻¹ * Real.Gamma s) := by
      rw [integral_comp_mul_left_Ioi g 0 hb, mul_zero, Real.Gamma_eq_integral hs]
      rfl
    _ = _ := by rw [← mul_assoc, hlast]

theorem cutoff_heat_mass {ν N : ℝ} (hν : 0 < ν) (hN : 0 < N) :
    (∫ t in Ioi (0 : ℝ),
      ((ν*t) ^ (-(9/20) : ℝ) * Real.exp (-(ν*N^2*t)/2)) ^ (10/7 : ℝ)) =
    ν ^ (-(9/14) : ℝ) *
      (((5/7 : ℝ)*ν*N^2) ^ (-(5/14) : ℝ) * Real.Gamma (5/14)) := by
  let b : ℝ := (5/7)*ν*N^2
  have hb : 0 < b := by dsimp [b]; positivity
  calc
    _ = ∫ t in Ioi (0 : ℝ), ν ^ (-(9/14) : ℝ) *
        (Real.exp (-(b*t)) * t ^ ((5/14 : ℝ)-1)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht' : 0 < t := ht
      rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
        ← Real.rpow_mul (mul_nonneg hν.le ht'.le), ← Real.exp_mul,
        show (-(9/20) : ℝ)*(10/7) = -(9/14) by norm_num,
        Real.mul_rpow hν.le ht'.le,
        show (5/14 : ℝ)-1 = -(9/14) by norm_num,
        show -(ν*N^2*t)/2*(10/7) = -(b*t) by dsimp [b]; ring]
      ring
    _ = _ := by
      rw [integral_const_mul, cutoff_gamma_scaled (by norm_num : (0 : ℝ) < 5/14) hb]
```

