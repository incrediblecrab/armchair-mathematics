```lean
open MeasureTheory Set ContDiff

private abbrev DilSpace := EuclideanSpace ℝ (Fin 3)

theorem normalization_measurable_slice_norm {F : ℝ × DilSpace → DilSpace}
    (hF : Continuous F) :
    Measurable (fun t : ℝ => (eLpNorm (fun x => F (t, x)) 2 volume).toReal) := by
  have hm : Measurable (fun z : ℝ × DilSpace => ‖F z‖ₑ ^ (2 : ℝ)) := by
    fun_prop
  have hL : Measurable (fun t : ℝ => ∫⁻ x : DilSpace, ‖F (t, x)‖ₑ ^ (2 : ℝ)) :=
    hm.lintegral_prod_right'
  have heq (t : ℝ) :
      eLpNorm (fun x => F (t, x)) 2 volume =
        (∫⁻ x : DilSpace, ‖F (t, x)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    have hc : Continuous (fun x : DilSpace => F (t, x)) := by fun_prop
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      hc.aestronglyMeasurable]
    norm_num
  simp_rw [heq]
  fun_prop

theorem normalization_force_time_integrable {f : DilSpace → ℝ → DilSpace}
    (hf : AdmissibleForce f) :
    IntegrableOn (fun t => (eLpNorm (fun x => f x t) 2 volume).toReal) (Ici (0 : ℝ)) := by
  let F : ℝ × DilSpace → DilSpace := fun z => f z.2 (max z.1 0)
  have hmap : MapsTo (fun z : ℝ × DilSpace => (z.2, max z.1 0)) univ
      (univ ×ˢ Ici 0) := fun z _ => ⟨mem_univ _, le_max_right _ _⟩
  have hc : Continuous F :=
    continuousOn_univ.mp (hf.smooth.continuousOn.comp (by fun_prop) hmap)
  have heq : (fun t => (eLpNorm (fun x => F (t, x)) 2 volume).toReal)
      =ᵐ[volume.restrict (Ici (0 : ℝ))]
        (fun t => (eLpNorm (fun x => f x t) 2 volume).toReal) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with t ht
    simp [F, max_eq_left (show 0 ≤ t from ht)]
  obtain ⟨A, _, hA⟩ := Problem.force_slice_L2_bound hf
  have hw : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(3 : ℝ))) :=
    integrable_one_add_norm (by norm_num)
  apply (hw.const_mul A).integrableOn.mono'
    ((normalization_measurable_slice_norm hc).aestronglyMeasurable.congr heq)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with t ht
  change 0 ≤ t at ht
  change ‖(eLpNorm (fun x => f x t) 2 volume).toReal‖ ≤ A * (1 + ‖t‖) ^ (-(3 : ℝ))
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg ht,
    Real.rpow_neg (by positivity), Real.rpow_ofNat, ← div_eq_mul_inv]
  exact (hA t ht).2

theorem normalization_spatial_scale (u : DilSpace → DilSpace) (hu : Continuous u)
    (a b : ℝ) (hb : 0 < b) :
    (eLpNorm (fun x : DilSpace => a • u (b • x)) 2 volume).toReal =
      |a| / (b * Real.sqrt b) * (eLpNorm u 2 volume).toReal := by
  have hdim : Module.finrank ℝ DilSpace = 3 := by simp [DilSpace]
  have hm : AEMeasurable (fun x : DilSpace => b • x) volume := by fun_prop
  have hc : ENNReal.ofReal ((b ^ 3)⁻¹) ≠ 0 := by positivity
  have hroot : ((b ^ 3)⁻¹) ^ (1 / 2 : ℝ) = (b * Real.sqrt b)⁻¹ := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_inv, show b ^ 3 = b ^ 2 * b by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hb.le]
  change (eLpNorm (a • (u ∘ (fun x : DilSpace => b • x))) 2 volume).toReal = _
  rw [eLpNorm_const_smul, ← eLpNorm_map_measure hu.aestronglyMeasurable hm,
    Measure.map_addHaar_smul volume hb.ne', hdim, abs_of_pos (inv_pos.mpr (pow_pos hb 3)),
    eLpNorm_smul_measure_of_ne_zero hc, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_rpow,
    show (1 / (2 : ENNReal)).toReal = 1 / 2 by norm_num,
    ENNReal.toReal_ofReal (by positivity), hroot]
  simp [Real.norm_eq_abs, div_eq_mul_inv, mul_assoc]

#check eLpNorm_mono_ae
#check integral_Ici_eq_integral_Ioi
#check setIntegral_congr_fun
#check iteratedFDerivWithin_comp_right
#check ContinuousLinearEquiv.iteratedFDerivWithin_comp_right
#check ContinuousLinearMap.iteratedFDerivWithin_comp_left
#check ContDiffWithinAt.iteratedFDerivWithin_comp_right
#check iteratedFDerivWithin_const_smul
#check InnerProductSpace.laplacian_eq_sum
```
