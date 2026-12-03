```lean
open MeasureTheory Set Filter Asymptotics
open scoped Topology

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
  have hi : IntegrableOn (fun x : ℝ => Int.fract x ^ 2 / x ^ 2) (Ioi 1) := by
    apply hgi.mono' (by fun_prop)
    exact Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact hbound x)
  refine ⟨hi, ?_⟩
  have h := integral_mono_ae hi hgi (Eventually.of_forall hbound)
  rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)] at h
  norm_num at h
  linarith

theorem hardy_zeta_floor_integral {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * ∫ t : ℝ in Ioi 1, (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have he : LSeries (fun _ : ℕ => (1 : ℂ)) s = riemannZeta s := by exact?
  have hcard (n : ℕ) : (Finset.Icc 1 n).card = n := by simp
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (1 : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard, Real.rpow_one] using
      (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop)
  rw [← he]
  simpa only [Complex.ofReal_one, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] using
    (LSeries_eq_mul_integral_of_nonneg (fun _ => (1 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1) hs
      hO (fun _ => zero_le_one))

#check integral_Ioi_cpow_of_lt
#check integrableOn_Ioi_cpow_of_lt
#check Complex.cpow_add
#check Int.fract
#check Int.natCast_floor_eq_floor
#check MeasureTheory.integral_comp_mul_left_Ioi
#check Real.fourierIntegral
#check Real.fourierIntegral_eq
#check MeasureTheory.Lp.fourierTransform
```
