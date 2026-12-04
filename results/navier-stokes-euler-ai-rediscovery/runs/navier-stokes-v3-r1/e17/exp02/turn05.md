```lean
open MeasureTheory Set Filter

private abbrev RestartSpace := EuclideanSpace ℝ (Fin 3)

private noncomputable def restartWeight (x : RestartSpace) : ℝ :=
  (1 + ‖x‖) ^ (-(9 : ℝ))

private theorem restartWeight_int : Integrable restartWeight := by
  exact integrable_one_add_norm (by norm_num [RestartSpace])

private theorem restart_force_L3 {f : RestartSpace → ℝ → RestartSpace}
    (hf : AdmissibleForce f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ 0,
      Integrable (fun x => ‖f x t‖^3) ∧
      lpNorm (fun x => f x t) 3 volume ≤ B / (1+t)^3 := by
  obtain ⟨C, hC, hpt⟩ := Problem.force_slice_pointwise hf
  let W := (∫ x, restartWeight x) ^ ((3:ℝ)⁻¹)
  have hW : 0 ≤ W := Real.rpow_nonneg
    (integral_nonneg fun x => Real.rpow_nonneg (by positivity : 0 ≤ 1 + ‖x‖) _) _
  refine ⟨C*W, mul_nonneg hC hW, ?_⟩
  intro t ht
  let d := C / (1+t)^3
  have hd : 0 ≤ d := div_nonneg hC (by positivity)
  have hm (x : RestartSpace) : ‖f x t‖^3 ≤ d^3 * restartWeight x := calc
    _ ≤ (d / (1+‖x‖)^3)^3 := pow_le_pow_left₀ (norm_nonneg _) (hpt x t ht) 3
    _ = _ := by
      unfold restartWeight
      rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, div_pow, ← pow_mul]
      norm_num [div_eq_mul_inv]
  have hfc := Problem.force_slice_continuous hf ht
  have hg := restartWeight_int.const_mul (d^3)
  have hi : Integrable (fun x => ‖f x t‖^3) := by
    apply hg.mono' (hfc.norm.pow 3).aestronglyMeasurable
    filter_upwards with x
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)] using hm x
  refine ⟨hi, ?_⟩
  have hI : (∫ x, ‖f x t‖^3) ≤ d^3 * ∫ x, restartWeight x := calc
    _ ≤ ∫ x, d^3 * restartWeight x := integral_mono hi hg hm
    _ = _ := integral_const_mul _ _
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hfc.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  calc
    _ ≤ (d^3 * ∫ x, restartWeight x) ^ ((3:ℝ)⁻¹) :=
      Real.rpow_le_rpow (integral_nonneg fun x => pow_nonneg (norm_nonneg _) 3) hI (by positivity)
    _ = d * W := by
      rw [Real.mul_rpow (pow_nonneg hd _) (integral_nonneg fun x =>
        Real.rpow_nonneg (by positivity : 0 ≤ 1 + ‖x‖) _)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd]
      norm_num
    _ = _ := by dsimp only [d]; ring

#check integral_add_left_eq_self
#check integral_add_right_eq_self
#check MeasureTheory.integral_add_left_eq_self
#check MeasurePreserving.integrable_comp_emb
#check MeasureTheory.measurePreserving_add_left
#check MeasurableEquiv.addLeft
#check integrable_indicator_iff
#check integral_indicator
#check Real.rpow_neg
#check lpNorm_add_le
#check Real.rpow_inv_natCast_pow
```
