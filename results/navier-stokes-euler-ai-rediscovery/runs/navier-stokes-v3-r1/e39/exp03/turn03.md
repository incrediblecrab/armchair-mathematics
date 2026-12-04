```lean
open MeasureTheory Set ContDiff InnerProductSpace
open scoped Laplacian

private abbrev DilSpace := EuclideanSpace ℝ (Fin 3)

theorem normalization_measurable_slice_norm {F : ℝ × DilSpace → DilSpace}
    (hF : Continuous F) :
    Measurable (fun t : ℝ => (eLpNorm (fun x => F (t, x)) 2 volume).toReal) := by
  have hm : Measurable (fun z : ℝ × DilSpace => ‖F z‖ₑ ^ (2 : ℝ)) := by fun_prop
  have hL : Measurable (fun t : ℝ => ∫⁻ x : DilSpace, ‖F (t, x)‖ₑ ^ (2 : ℝ)) :=
    hm.lintegral_prod_right'
  have heq (t : ℝ) :
      eLpNorm (fun x => F (t, x)) 2 volume =
        (∫⁻ x : DilSpace, ‖F (t, x)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    have hc : Continuous (fun x : DilSpace => F (t, x)) := by fun_prop
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hc.aestronglyMeasurable]
    norm_num
  simp_rw [heq]
  fun_prop

theorem normalization_force_time_integrable {f : DilSpace → ℝ → DilSpace}
    (hf : AdmissibleForce f) :
    IntegrableOn (fun t => (eLpNorm (fun x => f x t) 2 volume).toReal) (Ici (0 : ℝ)) := by
  let F : ℝ × DilSpace → DilSpace := fun z => f z.2 (max z.1 0)
  have hmap : MapsTo (fun z : ℝ × DilSpace => (z.2, max z.1 0)) univ
      (univ ×ˢ Ici 0) := fun z _ => ⟨mem_univ _, show 0 ≤ max z.1 0 from le_max_right _ _⟩
  have hc : Continuous F :=
    continuousOn_univ.mp (hf.smooth.continuousOn.comp (by fun_prop) hmap)
  have heq : (fun t => (eLpNorm (fun x => F (t, x)) 2 volume).toReal)
      =ᵐ[volume.restrict (Ici (0 : ℝ))]
        (fun t => (eLpNorm (fun x => f x t) 2 volume).toReal) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with t ht
    simp [F, max_eq_left (show 0 ≤ t from ht)]
  obtain ⟨C, hC, hCf⟩ := Problem.force_slice_pointwise hf
  let W : ℝ := (eLpNorm Problem.spatialWeight 2 volume).toReal
  have hA (t : ℝ) (ht : 0 ≤ t) :
      (eLpNorm (fun x => f x t) 2 volume).toReal ≤ C * W / (1+t)^3 := by
    let c : ℝ := C / (1+t)^3
    have hcn : 0 ≤ c := div_nonneg hC (by positivity)
    have hmajor : ∀ᵐ x ∂volume, ‖f x t‖ ≤ ‖(c • Problem.spatialWeight) x‖ :=
      Filter.Eventually.of_forall fun x => by
        change ‖f x t‖ ≤ ‖c * Problem.spatialWeight x‖
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcn (Problem.spatialWeight_nonneg x))]
        simpa only [c, Problem.spatialWeight, div_eq_mul_inv] using hCf x t ht
    have hg : MemLp (c • Problem.spatialWeight) 2 volume :=
      Problem.spatialWeight_memLp.const_smul c
    have hm := (Problem.force_slice_continuous hf ht).aestronglyMeasurable (μ := volume)
    calc
      _ ≤ (eLpNorm (c • Problem.spatialWeight) 2 volume).toReal :=
        ENNReal.toReal_mono hg.eLpNorm_lt_top.ne (eLpNorm_mono_ae hm hmajor)
      _ = c * W := by
        rw [eLpNorm_const_smul, ENNReal.toReal_mul]
        simp [W, Real.norm_eq_abs, abs_of_nonneg hcn]
      _ = _ := by dsimp [c]; ring
  have hw : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(3 : ℝ))) :=
    integrable_one_add_norm (by norm_num)
  apply (hw.const_mul (C * W)).integrableOn.mono'
    ((normalization_measurable_slice_norm hc).aestronglyMeasurable.congr heq)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with t ht
  change 0 ≤ t at ht
  change ‖(eLpNorm (fun x => f x t) 2 volume).toReal‖ ≤ C * W * (1 + ‖t‖) ^ (-(3 : ℝ))
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg ht,
    Real.rpow_neg (by positivity), Real.rpow_ofNat, ← div_eq_mul_inv]
  exact hA t ht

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
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    show (1 / (2 : ENNReal)).toReal = 1 / 2 by norm_num,
    ENNReal.toReal_ofReal (by positivity), hroot]
  simp [Real.norm_eq_abs, div_eq_mul_inv, mul_assoc]

theorem normalization_force_scale {f : DilSpace → ℝ → DilSpace} (hf : AdmissibleForce f)
    (a b k : ℝ) (hb : 0 < b) (hk : 0 < k) :
    (∫ s in Ici (0 : ℝ), (eLpNorm (fun x : DilSpace => a • f (b • x) (k*s)) 2 volume).toReal) =
    |a| / (b * Real.sqrt b) / k *
      ∫ t in Ici (0 : ℝ), (eLpNorm (fun x => f x t) 2 volume).toReal := by
  simp only [integral_Ici_eq_integral_Ioi]
  calc
    _ = ∫ s in Ioi (0 : ℝ), |a| / (b * Real.sqrt b) *
          (eLpNorm (fun x => f x (k*s)) 2 volume).toReal := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      exact normalization_spatial_scale _
        (Problem.force_slice_continuous hf (mul_nonneg hk.le (le_of_lt hs))) a b hb
    _ = _ := by
      rw [integral_const_mul, integral_comp_mul_left_Ioi
        (fun t => (eLpNorm (fun x => f x t) 2 volume).toReal) 0 hk, mul_zero, smul_eq_mul]
      ring

noncomputable def normalizationBudget (u : DilSpace → DilSpace) (f : DilSpace → ℝ → DilSpace) : ℝ :=
  (eLpNorm u 2 volume).toReal + ∫ t in Ici (0 : ℝ), (eLpNorm (fun x => f x t) 2 volume).toReal

theorem normalization_budget_scale {u : DilSpace → DilSpace} {f : DilSpace → ℝ → DilSpace}
    (hu : AdmissibleInit u) (hf : AdmissibleForce f) {ν b : ℝ} (hν : 0 < ν) (hb : 0 < b) :
    normalizationBudget (fun x => (b/ν) • u (b • x))
        (fun x s => (b^3/ν^2) • f (b • x) (b^2/ν*s)) =
      normalizationBudget u f / (ν * Real.sqrt b) := by
  unfold normalizationBudget
  rw [normalization_spatial_scale u hu.smooth.continuous _ _ hb,
    normalization_force_scale hf _ _ _ hb (div_pos (by positivity) hν),
    abs_of_pos (div_pos hb hν), abs_of_pos (div_pos (pow_pos hb 3) (pow_pos hν 2))]
  field_simp [hν.ne', hb.ne', (Real.sqrt_pos.2 hb).ne'] <;> ring

theorem normalization_select_data_dilation {u : DilSpace → DilSpace} {f : DilSpace → ℝ → DilSpace}
    (hu : AdmissibleInit u) (hf : AdmissibleForce f) {ν : ℝ} (hν : 0 < ν) :
    ∃ b : ℝ, 1 ≤ b ∧ 1 ≤ b^2/ν ∧
      normalizationBudget (fun x => (b/ν) • u (b • x))
        (fun x s => (b^3/ν^2) • f (b • x) (b^2/ν*s)) ≤ 1 := by
  let D := normalizationBudget u f
  let c := 1 + ν + |D| / ν
  have hc1 : 1 ≤ c := by dsimp [c]; linarith [div_nonneg (abs_nonneg D) hν.le]
  have hcν : ν ≤ c := by dsimp [c]; linarith [div_nonneg (abs_nonneg D) hν.le]
  have hc : 0 < c := by linarith
  have hcs : c ≤ c^2 := by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hc1)]
  refine ⟨c^2, hc1.trans hcs, (le_div_iff₀ hν).2 ?_, ?_⟩
  · have hs : 1 ≤ c^2 := hc1.trans hcs
    nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hs)]
  · rw [normalization_budget_scale hu hf hν (sq_pos_of_pos hc), Real.sqrt_sq hc.le,
      div_le_one (mul_pos hν hc)]
    change D ≤ ν * c
    have he : ν * c = ν + ν^2 + |D| := by dsimp [c]; field_simp; ring
    rw [he]
    linarith [sq_nonneg ν, le_abs_self D]

#check ContinuousLinearEquiv.smulOfUnit
#check ContinuousLinearEquiv.prodCongr
#check ContinuousLinearEquiv.iteratedFDeriv_comp_right
#check ContinuousLinearMap.iteratedFDeriv_comp_left
#check ContinuousLinearMap.norm_compContinuousMultilinearMap_le
#check ContinuousMultilinearMap.norm_compContinuousLinearMap_le
#check ContinuousMultilinearMap.compContinuousLinearMap_apply
#check uniqueDiffOn_Ici
#check UniqueDiffOn.prod
#check LinearMap.trace_smul
#check laplacian
example (u : DilSpace → DilSpace) (x : DilSpace) : Δ u x = Δ u x := by
  unfold laplacian
  trace_state
  rfl
```
