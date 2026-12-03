```lean
open MeasureTheory Set Filter Asymptotics
open scoped Topology

theorem hardy_zeta_floor_integral {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * ∫ t : ℝ in Ioi 1, (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have hcard (n : ℕ) : (Finset.Icc 1 n).card = n := by simp
  have hO : (fun n : ℕ => ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard, Real.rpow_one] using
      (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop)
  calc
    _ = LSeries (fun _ : ℕ => (1 : ℂ)) s := (LSeries_one_eq_riemannZeta hs).symm
    _ = _ := by
      simpa only [Complex.ofReal_one, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] using
        (LSeries_eq_mul_integral_of_nonneg (fun _ => (1 : ℝ))
          (by norm_num : (0 : ℝ) ≤ 1) hs hO (fun _ => zero_le_one))

noncomputable def hardyFractMellin (s : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 1, Complex.ofReal (Int.fract t) * (t : ℂ) ^ (-(s + 1))

theorem hardy_fract_mellin_integrable {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => Complex.ofReal (Int.fract t) * (t : ℂ) ^ (-(s + 1)))
      (Ioi 1) := by
  have ha : (-(s + 1)).re < -1 := by
    simp only [Complex.neg_re, Complex.add_re, Complex.one_re]; linarith
  have hi := integrableOn_Ioi_cpow_of_lt ha (by norm_num : (0 : ℝ) < 1)
  have hm : Measurable (fun t : ℝ => Complex.ofReal (Int.fract t)) :=
    Complex.continuous_ofReal.measurable.comp
      (show Measurable (fun t : ℝ => Int.fract t) by fun_prop)
  apply hi.norm.mono' (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  apply Eventually.of_forall
  intro t
  change ‖Complex.ofReal (Int.fract t) * (t : ℂ) ^ (-(s + 1))‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one t).le

theorem hardy_zeta_fract_mellin {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s / s = (s - 1)⁻¹ - hardyFractMellin s := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have ha : (-s).re < -1 := by simpa using hs
  have hf := hardy_fract_mellin_integrable (lt_trans zero_lt_one hs)
  have hi := integrableOn_Ioi_cpow_of_lt ha (by norm_num : (0 : ℝ) < 1)
  have he : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 1),
      (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) =
        (t : ℂ) ^ (-s) - Complex.ofReal (Int.fract t) * (t : ℂ) ^ (-(s + 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hfloor : (⌊t⌋₊ : ℝ) = t - Int.fract t := by
      rw [Int.fract, sub_sub_cancel]
      exact_mod_cast Int.natCast_floor_eq_floor ht0.le
    have hfloorC : (⌊t⌋₊ : ℂ) = (t : ℂ) - Complex.ofReal (Int.fract t) := by
      simpa only [Complex.ofReal_natCast, Complex.ofReal_sub] using
        congrArg Complex.ofReal hfloor
    rw [hfloorC, sub_mul]
    apply congrArg (fun z : ℂ => z - Complex.ofReal (Int.fract t) * (t : ℂ) ^ (-(s + 1)))
    calc
      _ = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-(s + 1)) := by rw [Complex.cpow_one]
      _ = _ := by rw [← Complex.cpow_add _ _ htC]; congr 1 <;> ring
  unfold hardyFractMellin
  rw [hardy_zeta_floor_integral hs, mul_div_cancel_left₀ _ hs0, integral_congr_ae he,
    integral_sub hi hf, integral_Ioi_cpow_of_lt ha (by norm_num : (0 : ℝ) < 1)]
  simp [show -s + 1 = -(s - 1) by ring, div_eq_mul_inv] <;>
    field_simp [sub_ne_zero.mpr hs1, sub_ne_zero.mpr hs1.symm] <;> ring

theorem hardy_filled_pull_formula {s : ℂ} (hs : 1 < s.re) :
    (1 - s⁻¹) * riemannZeta s = 1 - (s - 1) * hardyFractMellin s := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  calc
    _ = (s - 1) * (riemannZeta s / s) := by field_simp [hs0]
    _ = _ := by
      rw [hardy_zeta_fract_mellin hs, mul_sub, mul_inv_cancel₀ (sub_ne_zero.mpr hs1)]

#check mellin
#check mellin_differentiableAt_of_isBigO_rpow
#check mellin_hasDerivAt_of_isBigO_rpow
#check mellinConvergent_of_isBigO_rpow
#check hasDerivAt_integral_of_dominated_loc_of_deriv_le
#check Complex.norm_cpow_eq_rpow_re_of_pos
#check Complex.norm_cpow_eq_rpow_re_of_nonneg
#check Complex.differentiableAt_const_cpow
#check MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
#check Finset.sum_mul_sq_le_sq_mul_sq
```
