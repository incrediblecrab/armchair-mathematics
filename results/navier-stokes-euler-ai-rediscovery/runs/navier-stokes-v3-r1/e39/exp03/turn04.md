```lean
open MeasureTheory Set ContDiff InnerProductSpace
open scoped Laplacian

private abbrev X := EuclideanSpace ℝ (Fin 3)

theorem normalization_spatial_scale (u : X → X) (hu : Continuous u)
    (a b : ℝ) (hb : 0 < b) :
    (eLpNorm (fun x : X => a • u (b • x)) 2 volume).toReal =
      |a| / (b * Real.sqrt b) * (eLpNorm u 2 volume).toReal := by
  have hdim : Module.finrank ℝ X = 3 := by simp [X]
  have hm : AEMeasurable (fun x : X => b • x) volume := by fun_prop
  have hc : ENNReal.ofReal ((b ^ 3)⁻¹) ≠ 0 := by positivity
  have hroot : ((b ^ 3)⁻¹) ^ (1 / 2 : ℝ) = (b * Real.sqrt b)⁻¹ := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_inv, show b ^ 3 = b ^ 2 * b by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hb.le]
  change (eLpNorm (a • (u ∘ (fun x : X => b • x))) 2 volume).toReal = _
  rw [eLpNorm_const_smul, ← eLpNorm_map_measure hu.aestronglyMeasurable hm,
    Measure.map_addHaar_smul volume hb.ne', hdim, abs_of_pos (inv_pos.mpr (pow_pos hb 3)),
    eLpNorm_smul_measure_of_ne_zero hc, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    show (1 / (2 : ENNReal)).toReal = 1 / 2 by norm_num,
    ENNReal.toReal_ofReal (by positivity), hroot]
  simp [Real.norm_eq_abs, div_eq_mul_inv, mul_assoc]

theorem normalization_force_scale {f : X → ℝ → X} (hf : AdmissibleForce f)
    (a b k : ℝ) (hb : 0 < b) (hk : 0 < k) :
    (∫ s in Ici (0 : ℝ), (eLpNorm (fun x : X => a • f (b • x) (k*s)) 2 volume).toReal) =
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

noncomputable def normalizationBudget (u : X → X) (f : X → ℝ → X) : ℝ :=
  (eLpNorm u 2 volume).toReal + ∫ t in Ici (0 : ℝ), (eLpNorm (fun x => f x t) 2 volume).toReal

theorem normalization_budget_scale {u : X → X} {f : X → ℝ → X}
    (hu : AdmissibleInit u) (hf : AdmissibleForce f) {ν b : ℝ} (hν : 0 < ν) (hb : 0 < b) :
    normalizationBudget (fun x => (b/ν) • u (b • x))
        (fun x s => (b^3/ν^2) • f (b • x) (b^2/ν*s)) =
      normalizationBudget u f / (ν * Real.sqrt b) := by
  unfold normalizationBudget
  rw [normalization_spatial_scale u hu.smooth.continuous _ _ hb,
    normalization_force_scale hf _ _ _ hb (div_pos (by positivity) hν),
    abs_of_pos (div_pos hb hν), abs_of_pos (div_pos (pow_pos hb 3) (pow_pos hν 2))]
  field_simp [hν.ne', hb.ne', (Real.sqrt_pos.2 hb).ne'] <;> ring

theorem normalization_select_data_dilation {u : X → X} {f : X → ℝ → X}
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
    have he : ν * c = ν + ν^2 + |D| := by dsimp [c]; field_simp <;> ring
    rw [he]
    linarith [sq_nonneg ν, le_abs_self D]

private noncomputable def dilEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : ℝ) (hb : b ≠ 0) : E ≃L[ℝ] E where
  toFun := fun x => b • x
  invFun := fun x => b⁻¹ • x
  map_add' := smul_add b
  map_smul' := fun r x => smul_comm b r x
  left_inv := fun x => by simp [smul_smul, hb]
  right_inv := fun x => by simp [smul_smul, hb]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem dilDecay {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃L[ℝ] E) (M : F →L[ℝ] F) (s : Set E) (hs : UniqueDiffOn ℝ s)
    (hLs : L ⁻¹' s = s) (ρ : E → ℝ) (hρ : ∀ x ∈ s, 1 ≤ ρ x)
    (hinc : ∀ x ∈ s, ρ x ≤ ρ (L x)) (f : E → F) (hf : ContDiffOn ℝ ∞ f s)
    (hd : ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ m f s x‖ ≤ C / ρ x ^ K)
    (m : ℕ) (K : ℝ) : ∃ C : ℝ, ∀ x ∈ s,
      ‖iteratedFDerivWithin ℝ m (M ∘ f ∘ L) s x‖ ≤ C / ρ x ^ K := by
  have hm : MapsTo L s s := fun x hx => show x ∈ L ⁻¹' s by rwa [hLs]
  have hfL := hf.comp L.contDiff.contDiffOn hm
  obtain ⟨C,hC⟩ := hd m (max K 0)
  let J := ‖M‖ * ‖L.toContinuousLinearMap‖ ^ m
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  refine ⟨J * max C 0, ?_⟩
  intro x hx
  have hxρ : 0 < ρ x := lt_of_lt_of_le zero_lt_one (hρ x hx)
  have hLρ : 0 < ρ (L x) := hxρ.trans_le (hinc x hx)
  have hdρ : ρ x ^ K ≤ ρ (L x) ^ max K 0 :=
    (Real.rpow_le_rpow_of_exponent_le (hρ x hx) (le_max_left K 0)).trans
      (Real.rpow_le_rpow hxρ.le (hinc x hx) (le_max_right _ _))
  have hd' := (hC (L x) (hm hx)).trans
    ((div_le_div_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hLρ.le _)).trans
      (div_le_div_of_nonneg_left (le_max_right _ _) (Real.rpow_pos_of_pos hxρ _) hdρ))
  have he := L.iteratedFDerivWithin_comp_right f hs (hm hx) m
  rw [hLs] at he
  rw [M.iteratedFDerivWithin_comp_left (hfL x hx) hs hx (by simp), he]
  calc
    _ ≤ ‖M‖ * _ := M.norm_compContinuousMultilinearMap_le _
    _ ≤ ‖M‖ * (‖iteratedFDerivWithin ℝ m f s (L x)‖ *
          ∏ _i : Fin m, ‖L.toContinuousLinearMap‖) :=
      mul_le_mul_of_nonneg_left
        (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (norm_nonneg _)
    _ = J * ‖iteratedFDerivWithin ℝ m f s (L x)‖ := by simp [J]; ring
    _ ≤ J * (max C 0 / ρ x ^ K) := mul_le_mul_of_nonneg_left hd' hJ
    _ = _ := by ring

private theorem dilFDeriv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : E → F) (a b : ℝ) (x : E) (hu : DifferentiableAt ℝ u (b • x)) :
    fderiv ℝ (fun y : E => a • u (b • y)) x = (a*b) • fderiv ℝ u (b • x) := by
  let L := b • ContinuousLinearMap.id ℝ E
  let M := a • ContinuousLinearMap.id ℝ F
  have h := (M.hasFDerivAt.comp x (hu.hasFDerivAt.comp x L.hasFDerivAt)).fderiv
  change fderiv ℝ (M ∘ u ∘ L) x = _
  rw [h]
  ext z
  change a • ((fderiv ℝ u (b • x)) (b • z)) = (a*b) • _
  rw [map_smul, smul_smul]

theorem normalization_init_scaled {u : X → X} (hu : AdmissibleInit u)
    (a b : ℝ) (hb : 1 ≤ b) : AdmissibleInit (fun x => a • u (b • x)) := by
  have hbp : 0 < b := zero_lt_one.trans_le hb
  let L := dilEquiv X b hbp.ne'
  let M := a • ContinuousLinearMap.id ℝ X
  constructor
  · exact M.contDiff.comp (hu.smooth.comp L.contDiff)
  · intro x
    unfold divR
    rw [dilFDeriv _ _ _ _ (hu.smooth.differentiable (by simp) _)]
    change LinearMap.trace ℝ X ((a*b) • (fderiv ℝ u (b • x)).toLinearMap) = 0
    rw [map_smul]
    change (a*b) • divR u (b • x) = 0
    rw [hu.div_free, smul_zero]
  · intro m K
    have h := dilDecay L M univ uniqueDiffOn_univ rfl (fun x => 1 + ‖x‖)
      (fun x _ => by linarith [norm_nonneg x])
      (fun x _ => by
        change 1 + ‖x‖ ≤ 1 + ‖b • x‖
        rw [norm_smul, Real.norm_of_nonneg hbp.le]
        nlinarith [mul_nonneg (sub_nonneg.mpr hb) (norm_nonneg x)])
      u hu.smooth.contDiffOn (by simpa using hu.decay) m K
    simpa using h

theorem normalization_force_scaled {f : X → ℝ → X} (hf : AdmissibleForce f)
    (a b k : ℝ) (hb : 1 ≤ b) (hk : 1 ≤ k) :
    AdmissibleForce (fun x t => a • f (b • x) (k*t)) := by
  have hbp : 0 < b := zero_lt_one.trans_le hb
  have hkp : 0 < k := zero_lt_one.trans_le hk
  let S : Set (X × ℝ) := univ ×ˢ Ici 0
  let L := (dilEquiv X b hbp.ne').prodCongr (dilEquiv ℝ k hkp.ne')
  let M := a • ContinuousLinearMap.id ℝ X
  have hLs : L ⁻¹' S = S := by
    ext z
    change (True ∧ 0 ≤ k*z.2) ↔ (True ∧ 0 ≤ z.2)
    simp [mul_nonneg_iff_of_pos_left hkp]
  have hm : MapsTo L S S := fun x hx => show x ∈ L ⁻¹' S by rwa [hLs]
  constructor
  · exact M.contDiff.comp_contDiffOn (hf.smooth.comp L.contDiff.contDiffOn hm)
  · intro m K
    obtain ⟨C,hC⟩ := dilDecay L M S (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici _)) hLs
      (fun z => 1 + ‖z.1‖ + z.2)
      (fun z hz => by have h := (show 0 ≤ z.2 from hz.2); linarith [norm_nonneg z.1])
      (fun z hz => by
        change 1 + ‖z.1‖ + z.2 ≤ 1 + ‖b • z.1‖ + k*z.2
        rw [norm_smul, Real.norm_of_nonneg hbp.le]
        nlinarith [mul_nonneg (sub_nonneg.mpr hb) (norm_nonneg z.1),
          mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ z.2 from hz.2)])
      (↿f) hf.smooth (fun i e => by
        obtain ⟨C,hC⟩ := hf.decay i e
        exact ⟨C,fun z hz => hC z.1 z.2 hz.2⟩) m K
    exact ⟨C, fun x t ht => hC (x,t) ⟨mem_univ _,ht⟩⟩

set_option pp.notation false in
set_option pp.fullNames true in
#check fun (u : X → X) (x : X) => Δ u x

#check InnerProductSpace.gradient
#check gradient
#check laplacian_eq_sum
#check Laplacian.laplacian
#check HasDerivWithinAt.comp
#check HasDerivWithinAt.scomp
#check HasFDerivWithinAt.comp_hasDerivWithinAt
#check ContinuousMultilinearMap.map_smul_univ
#check MeasureTheory.integral_smul_measure
#check MeasureTheory.integral_map
#check MeasureTheory.MemLp.comp_measurePreserving
#check MeasureTheory.memLp_map_measure_iff
```
