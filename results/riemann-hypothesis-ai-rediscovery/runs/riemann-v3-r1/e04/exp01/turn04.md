```lean
open MeasureTheory Set Filter Asymptotics
open scoped Topology

theorem hardy_measurable_fract : Measurable (fun x : ℝ => Int.fract x) := by
  first
  | exact Int.measurable_fract
  | fun_prop
  | unfold Int.fract
    apply measurable_id.sub
    apply Measurable.comp (g := fun n : ℤ => (n : ℝ)) (f := fun x : ℝ => ⌊x⌋)
    · exact measurable_of_countable _
    · first | exact Int.measurable_floor | fun_prop | measurability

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
    (hardy_measurable_fract.pow_const 2).div (measurable_id.pow_const 2)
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

theorem hardy_floor_LSeries {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun _ : ℕ => (1 : ℂ)) s =
      s * ∫ t : ℝ in Ioi 1, (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have hcard (n : ℕ) : (Finset.Icc 1 n).card = n := by simp
  have hO : (fun n : ℕ => ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard, Real.rpow_one] using
      (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop)
  simpa only [Complex.ofReal_one, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] using
    (LSeries_eq_mul_integral_of_nonneg (fun _ => (1 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1) hs
      hO (fun _ => zero_le_one))

theorem hardy_zeta_floor_integral {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * ∫ t : ℝ in Ioi 1, (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  rw [← hardy_floor_LSeries hs]
  first
  | exact (LSeries_one_eq_riemannZeta hs).symm
  | exact (LSeries_one_eq_riemannZeta s hs).symm
  | rw [zeta_eq_tsum_one_div_nat_cpow hs]
    unfold LSeries
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · subst n
      have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
      simp [LSeries.term, Complex.zero_cpow hs0]
    · simp [LSeries.term, hn]

theorem hardy_fract_mellin_integrable {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => (Int.fract t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  have ha : (-(s + 1)).re < -1 := by simp; linarith
  have hi := integrableOn_Ioi_cpow_of_lt ha (by norm_num : (0 : ℝ) < 1)
  have hm := Complex.continuous_ofReal.measurable.comp hardy_measurable_fract
  apply hi.norm.mono' (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  apply Eventually.of_forall
  intro t
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one t).le

theorem hardy_zeta_fract_mellin {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s / s = (s - 1)⁻¹ -
      ∫ t : ℝ in Ioi 1, (Int.fract t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have ha : (-s).re < -1 := by simpa using hs
  have hf := hardy_fract_mellin_integrable (lt_trans zero_lt_one hs)
  have hi := integrableOn_Ioi_cpow_of_lt ha (by norm_num : (0 : ℝ) < 1)
  have he : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 1),
      (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) =
        (t : ℂ) ^ (-s) - (Int.fract t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hfloor : (⌊t⌋₊ : ℝ) = t - Int.fract t := by
      rw [Int.fract, sub_sub_cancel]
      exact_mod_cast Int.natCast_floor_eq_floor ht0.le
    have hfloorC : (⌊t⌋₊ : ℂ) = (t : ℂ) - (Int.fract t : ℂ) := by exact_mod_cast hfloor
    rw [hfloorC, sub_mul]
    congr 1
    calc
      _ = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-(s + 1)) := by rw [Complex.cpow_one]
      _ = _ := by rw [← Complex.cpow_add _ _ htC]; congr 1 <;> ring
  rw [hardy_zeta_floor_integral hs, mul_div_cancel_left₀ _ hs0, integral_congr_ae he,
    integral_sub hi hf, integral_Ioi_cpow_of_lt ha (by norm_num : (0 : ℝ) < 1)]
  simp [show -s + 1 = -(s - 1) by ring, div_eq_mul_inv]
```
