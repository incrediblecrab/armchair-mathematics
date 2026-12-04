```lean
open scoped ENNReal NNReal

private theorem interpolation_236 {F : Type*} [NormedAddCommGroup F] {u : V → F}
    (hu : AEStronglyMeasurable u volume) :
    eLpNorm u 3 volume ≤
      eLpNorm u 2 volume ^ (1 / 2 : ℝ) * eLpNorm u 6 volume ^ (1 / 2 : ℝ) := by
  let w := fun x : V => Real.sqrt ‖u x‖
  have hw : AEStronglyMeasurable w volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hu.norm
  let _ : (4 : ℝ≥0∞).HolderTriple 12 3 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  have H := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
    (p := 4) (q := 12) (r := 3) (fun a b : ℝ => a * b) 1
    (continuous_fst.mul continuous_snd) hw hw
    (Filter.Eventually.of_forall fun x => by simp [norm_mul])
  have heq : (fun x => w x * w x) = (fun x => ‖u x‖) :=
    funext fun x => Real.mul_self_sqrt (norm_nonneg _)
  have he (p : ℝ≥0∞) : eLpNorm w p volume =
      eLpNorm u (p * ENNReal.ofReal (1 / 2 : ℝ)) volume ^ (1 / 2 : ℝ) := by
    simpa only [w, Real.sqrt_eq_rpow] using
      eLpNorm_norm_rpow (p := p) u hu (by norm_num : (0 : ℝ) < 1 / 2)
  have h4 : (4 : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ) = 2 := by
    have H : ENNReal.ofReal (4 * (1 / 2 : ℝ)) = ENNReal.ofReal 4 * ENNReal.ofReal (1 / 2 : ℝ) :=
      ENNReal.ofReal_mul (by norm_num)
    norm_num at H ⊢
    exact H.symm
  have h12 : (12 : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ) = 6 := by
    have H : ENNReal.ofReal (12 * (1 / 2 : ℝ)) = ENNReal.ofReal 12 * ENNReal.ofReal (1 / 2 : ℝ) :=
      ENNReal.ofReal_mul (by norm_num)
    norm_num at H ⊢
    exact H.symm
  change eLpNorm (fun x => w x * w x) 3 volume ≤ _ at H
  simpa only [heq, eLpNorm_norm u hu, ENNReal.coe_one, one_mul, he, h4, h12] using H

private theorem convection_holder {u : V → V} (hu : AEStronglyMeasurable u volume)
    (hDu : AEStronglyMeasurable (fderiv ℝ u) volume) :
    eLpNorm (fun x => fderiv ℝ u x (u x)) 2 volume ≤
      eLpNorm (fderiv ℝ u) 6 volume * eLpNorm u 3 volume := by
  let _ : (6 : ℝ≥0∞).HolderTriple 3 2 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  have H := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 6) (q := 3) (r := 2)
    (fun (A : V →L[ℝ] V) (x : V) => A x) 1
    (continuous_fst.clm_apply continuous_snd) hDu hu
    (Filter.Eventually.of_forall fun x => by simpa using (fderiv ℝ u x).le_opNorm (u x))
  simpa using H

private theorem sobolev_26_compact {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {u : V → F} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    eLpNorm u 6 volume ≤
      (SNormLESNormFDerivOfEqConst F (volume : Measure V) 2 : ℝ≥0∞) *
        eLpNorm (fderiv ℝ u) 2 volume := by
  have H := eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure V) hu hc
    (p := (2 : ℝ≥0)) (p' := (6 : ℝ≥0)) (by norm_num)
    (by norm_num [V]) (by norm_num [V])
  simpa using H

private theorem convection_compact :
    ∃ A B : ℝ≥0, ∀ (u : V → V), ContDiff ℝ ∞ u → HasCompactSupport u →
      eLpNorm (fun x => fderiv ℝ u x (u x)) 2 volume ≤
        (B * eLpNorm (fderiv ℝ (fderiv ℝ u)) 2 volume) *
          (eLpNorm u 2 volume ^ (1 / 2 : ℝ) *
            (A * eLpNorm (fderiv ℝ u) 2 volume) ^ (1 / 2 : ℝ)) := by
  refine ⟨SNormLESNormFDerivOfEqConst V (volume : Measure V) 2,
    SNormLESNormFDerivOfEqConst (V →L[ℝ] V) (volume : Measure V) 2, ?_⟩
  intro u hu hc
  have hd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  have h1 := sobolev_26_compact (hu.of_le (by simp)) hc
  have h2 := sobolev_26_compact (hd.of_le (by simp)) (hc.fderiv ℝ)
  have h3 := interpolation_236 hu.continuous.aestronglyMeasurable
  apply (convection_holder hu.continuous.aestronglyMeasurable
    hd.continuous.aestronglyMeasurable).trans
  exact mul_le_mul' h2 (h3.trans
    (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h1 (by norm_num))))
```
