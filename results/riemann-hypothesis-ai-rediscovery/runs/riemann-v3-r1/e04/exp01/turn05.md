```lean
open MeasureTheory Set Filter Asymptotics
open scoped Topology Interval

theorem hardy_zeta_floor_integral {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * ∫ t : ℝ in Ioi 1, (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have hcard (n : ℕ) : (Finset.Icc 1 n).card = n := by simp
  have hO : (fun n : ℕ => ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard, Real.rpow_one] using
      (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop)
  rw [← LSeries_one_eq_riemannZeta hs]
  simpa only [Complex.ofReal_one, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] using
    (LSeries_eq_mul_integral_of_nonneg (fun _ => (1 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1) hs
      hO (fun _ => zero_le_one))

noncomputable def hardyFractMellin (s : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 1, Complex.ofReal (Int.fract t) * (t : ℂ) ^ (-(s + 1))

theorem hardy_fract_mellin_integrable {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => Complex.ofReal (Int.fract t) * (t : ℂ) ^ (-(s + 1)))
      (Ioi 1) := by
  have ha : (-(s + 1)).re < -1 := by
    simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
    linarith
  have hi := integrableOn_Ioi_cpow_of_lt ha (by norm_num : (0 : ℝ) < 1)
  have hm : Measurable (fun t : ℝ => Complex.ofReal (Int.fract t)) := by
    exact Complex.continuous_ofReal.measurable.comp
      (show Measurable (fun t : ℝ => Int.fract t) by fun_prop)
  apply hi.norm.mono' (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  apply Eventually.of_forall
  intro t
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one t).le

theorem hardy_zeta_fract_mellin {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s / s = (s - 1)⁻¹ - hardyFractMellin s := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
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
  simp [show -s + 1 = -(s - 1) by ring, div_eq_mul_inv]

theorem hardy_filled_pull_formula {s : ℂ} (hs : 1 < s.re) :
    (1 - s⁻¹) * riemannZeta s = 1 - (s - 1) * hardyFractMellin s := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  calc
    _ = (s - 1) * (riemannZeta s / s) := by field_simp [hs0]
    _ = _ := by
      rw [hardy_zeta_fract_mellin hs, mul_sub, mul_inv_cancel₀ (sub_ne_zero.mpr hs1)]

-- On normalized monomials, the Mellin transform gives geometric coefficient
-- sequences. Their infinite coefficient inner products are exactly the L² ones.
theorem hardy_monomial_parseval (n m : ℕ) :
    HasSum (fun k : ℕ =>
      (1 - 1 / ((n : ℝ) + 1))^k * (1 - 1 / ((m : ℝ) + 1))^k)
      (∫ x : ℝ in 0..1, (((n : ℝ) + 1) * x^n) * (((m : ℝ) + 1) * x^m)) := by
  let u (j : ℕ) : ℝ := 1 - 1 / ((j : ℝ) + 1)
  have hu (j : ℕ) : 0 ≤ u j ∧ u j < 1 := by
    have hp : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    constructor
    · exact sub_nonneg.mpr ((div_le_one hp).2 (by linarith [Nat.cast_nonneg (α := ℝ) j]))
    · exact sub_lt_self _ (one_div_pos.mpr hp)
  have hprod : u n * u m < 1 :=
    (mul_le_of_le_one_right (hu n).1 (hu m).2.le).trans_lt (hu n).2
  have hgeom := hasSum_geometric_of_lt_one (mul_nonneg (hu n).1 (hu m).1) hprod
  have hval : (∫ x : ℝ in 0..1, (((n : ℝ) + 1) * x^n) * (((m : ℝ) + 1) * x^m)) =
      (1 - u n * u m)⁻¹ := by
    simp_rw [mul_mul_mul_comm (((n : ℝ) + 1)) _ (((m : ℝ) + 1)) _, ← pow_add]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero (n + m)), sub_zero]
    push_cast
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    have hd : 1 - u n * u m =
        ((n : ℝ) + m + 1) / (((n : ℝ) + 1) * ((m : ℝ) + 1)) := by
      dsimp [u]
      field_simp <;> ring
    rw [hd, inv_div]
    ring
  rw [hval]
  simpa only [mul_pow, u] using hgeom
```
