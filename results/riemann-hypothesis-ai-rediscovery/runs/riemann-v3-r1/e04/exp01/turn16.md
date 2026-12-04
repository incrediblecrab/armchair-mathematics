```lean
open MeasureTheory Set Filter

noncomputable def hardyFractMellin (s : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 1, Complex.ofReal (Int.fract t) * (t : ℂ) ^ (-(s + 1))

theorem hardy_fraction_energy :
    IntegrableOn (fun x : ℝ => Int.fract x ^ 2 / x ^ 2) (Ioi 1) ∧
    (1 + ∫ x : ℝ in Ioi 1, Int.fract x ^ 2 / x ^ 2) ≤ 2 := by
  have hp (x : ℝ) : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    simp
  have hgi := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := 1) (by norm_num) (by norm_num)
  have hbound (x : ℝ) : Int.fract x ^ 2 / x ^ 2 ≤ x ^ (-2 : ℝ) := by
    rw [hp, div_eq_mul_inv]
    have h := pow_le_pow_left₀ (Int.fract_nonneg x) (Int.fract_lt_one x).le 2
    simpa using mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (sq_nonneg x))
  have hm : Measurable (fun x : ℝ => Int.fract x ^ 2 / x ^ 2) :=
    ((show Measurable (fun x : ℝ => Int.fract x) by fun_prop).pow_const 2).div
      (measurable_id.pow_const 2)
  have hi : IntegrableOn (fun x : ℝ => Int.fract x ^ 2 / x ^ 2) (Ioi 1) := by
    apply hgi.mono' hm.aestronglyMeasurable
    exact Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact hbound x)
  refine ⟨hi, ?_⟩
  have h := integral_mono_ae hi hgi (Eventually.of_forall hbound)
  rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)] at h
  norm_num at h
  linarith

-- The precise Q = 1 obstruction, directly in Mellin space.
theorem hardy_mellin_energy_gap {s : ℂ} (hl : 1 / 2 < s.re)
    (hfix : (s - 1) * hardyFractMellin s = 1) :
    2 * s.re - 1 ≤ ‖s - 1‖ ^ 2 * ∫ x : ℝ in Ioi 1, Int.fract x ^ 2 / x ^ 2 := by
  let R := ‖s - 1‖
  let b := 2 * s.re - 1
  let f (t : ℝ) := Complex.ofReal (Int.fract t) * (t : ℂ) ^ (-(s + 1))
  let p (t : ℝ) := Int.fract t ^ 2 / t ^ 2
  let q (t : ℝ) := t ^ (-2 * s.re)
  have hb : 0 < b := by dsimp [b]; linarith
  have hR : 0 ≤ R := norm_nonneg _
  have ha : -2 * s.re < -1 := by linarith
  have hp : IntegrableOn p (Ioi 1) := hardy_fraction_energy.1
  have hq : IntegrableOn q (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt ha (by norm_num : (0 : ℝ) < 1)
  have hqv : (∫ t : ℝ in Ioi 1, q t) = b⁻¹ := by
    dsimp only [q]
    rw [integral_Ioi_rpow_of_lt ha (by norm_num : (0 : ℝ) < 1),
      show -2 * s.re + 1 = -b by dsimp [b]; ring]
    simp
  have hlow : 1 ≤ R * ∫ t : ℝ in Ioi 1, ‖f t‖ := calc
    (1 : ℝ) = R * ‖∫ t : ℝ in Ioi 1, f t‖ := by
      change 1 = ‖s - 1‖ * ‖hardyFractMellin s‖
      rw [← norm_mul, hfix, norm_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hR
  have hpoint : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 1),
      2 * b * R * ‖f t‖ ≤ R ^ 2 * p t + b ^ 2 * q t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have hker : t ^ (-(s + 1)).re = t ^ (-s.re) / t := by
      rw [show (-(s + 1)).re = -s.re + (-1 : ℝ) by simp; ring,
        Real.rpow_add ht0, Real.rpow_neg_one, div_eq_mul_inv]
    have hsquare : (t ^ (-s.re)) ^ 2 = q t := by
      rw [pow_two, ← Real.rpow_add ht0]
      dsimp only [q]
      congr 1 <;> ring
    calc
      _ = 2 * (R * (Int.fract t / t)) * (b * t ^ (-s.re)) := by
        dsimp only [f]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t),
          Complex.norm_cpow_eq_rpow_re_of_pos ht0, hker]
        ring
      _ ≤ (R * (Int.fract t / t)) ^ 2 + (b * t ^ (-s.re)) ^ 2 := by
        nlinarith only [sq_nonneg (R * (Int.fract t / t) - b * t ^ (-s.re))]
      _ = _ := by simp only [mul_pow, div_pow, hsquare, p]
  have hbig : IntegrableOn (fun t => R ^ 2 * p t + b ^ 2 * q t) (Ioi 1) :=
    (hp.const_mul _).add (hq.const_mul _)
  have hsum := integral_mono_of_nonneg
    (Eventually.of_forall (fun t : ℝ => show 0 ≤ 2 * b * R * ‖f t‖ by positivity))
    hbig hpoint
  have hbi : b ^ 2 * b⁻¹ = b := by
    rw [pow_two, mul_assoc, mul_inv_cancel₀ hb.ne', mul_one]
  simp only [integral_add (hp.const_mul _) (hq.const_mul _), integral_const_mul, hqv, hbi] at hsum
  change b ≤ R ^ 2 * ∫ t : ℝ in Ioi 1, p t
  nlinarith only [hsum, mul_le_mul_of_nonneg_left hlow (show 0 ≤ 2*b by positivity)]
```
