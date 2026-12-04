```lean
open MeasureTheory
open scoped ComplexConjugate

theorem hardy_mode_add_conj {T : ℝ} [Fact (0 < T)]
    (B : C(AddCircle T, ℂ)) (n : ℤ) :
    (∫ t, fourier (-n) t * (↑(2 * (B t).re) : ℂ) ∂AddCircle.haarAddCircle) =
      fourierCoeff B n + conj (fourierCoeff B (-n)) := by
  let μ : Measure (AddCircle T) := AddCircle.haarAddCircle
  have intC (f : AddCircle T → ℂ) (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (z : ℂ) : (↑(2 * z.re) : ℂ) = z + conj z := by
    apply Complex.ext <;> simp <;> ring
  change _ = (∫ t, fourier (-n) t * B t ∂μ) + conj (∫ t, fourier (- -n) t * B t ∂μ)
  simp only [neg_neg]
  rw [← integral_conj, ← integral_add]
  · apply integral_congr_ae
    filter_upwards with t
    rw [he, mul_add, map_mul, ← fourier_neg]
  · exact intC _ ((fourier (-n)).continuous.mul B.continuous)
  · apply intC
    fun_prop

theorem hardy_positive_modes_pairing {T : ℝ} [Fact (0 < T)] (j : ℕ) (n : ℤ) (a : ℂ) :
    (∫ t : AddCircle T, fourier (-n) t * (a * fourier (j + 1 : ℤ) t)
      ∂AddCircle.haarAddCircle) = if (j + 1 : ℤ) = n then a else 0 := by
  calc
    _ = ∫ t : AddCircle T, a * (fourier (-n) t * fourier (j + 1 : ℤ) t)
          ∂AddCircle.haarAddCircle := by
        apply integral_congr_ae
        filter_upwards with t
        ring
    _ = a * fourierCoeff (fourier (j + 1 : ℤ) : C(AddCircle T, ℂ)) n := integral_const_mul ..
    _ = _ := by
      rw [fourierCoeff_fourier]
      by_cases h : (j + 1 : ℤ) = n <;> simp [h, Pi.single_apply, Ne.symm]

#check hasSum_integral_of_summable_integral_norm
#check MeasureTheory.hasSum_integral_of_summable_integral_norm
#check MeasureTheory.integral_tendsto_of_tendstoUniformlyOn
#check fourierCoeffL
#check fourierCoeffCLM
#check ContinuousMap.norm_coe_le_norm
#check ContinuousMap.integral
#check MeasureTheory.integralCLM
#check HasSum.tsum_eq
#check summable_of_sum_range_le
#check Complex.hasSum_taylorSeries_on_ball
#check Complex.hasSum_taylorSeries_on_ball'
#check Complex.taylorSeries_eq_on_ball
#check Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
```
