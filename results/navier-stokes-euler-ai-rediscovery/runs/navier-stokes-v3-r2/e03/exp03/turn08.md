```lean
private theorem strain_cutoff_gradient {η g : V → ℝ} {x : V}
    (hη : DifferentiableAt ℝ η x) (hg : DifferentiableAt ℝ g x) :
    ‖fderiv ℝ (fun y => η y * g y) x‖ ^ 2 ≤
      2 * (η x ^ 2 * ‖fderiv ℝ g x‖ ^ 2 + ‖fderiv ℝ η x‖ ^ 2 * g x ^ 2) := by
  let a := |η x| * ‖fderiv ℝ g x‖
  let b := |g x| * ‖fderiv ℝ η x‖
  have hn : ‖fderiv ℝ (fun y => η y * g y) x‖ ≤ a + b := by
    change ‖fderiv ℝ (η * g) x‖ ≤ a + b
    rw [(hη.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
    calc
      _ ≤ _ := norm_add_le _ _
      _ = a + b := by simp [a, b, norm_smul, Real.norm_eq_abs, add_comm]
  calc
    _ ≤ (a + b) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith only [sq_nonneg (a - b)]
    _ = _ := by simp only [a, b, mul_pow, sq_abs]; ring

private theorem strain_sobolev :
    ∃ C : NNReal, ∀ φ : V → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      eLpNorm φ 6 volume ≤ (C : ENNReal) * eLpNorm (fderiv ℝ φ) 2 volume := by
  have hdim : Module.finrank ℝ V = 3 := by simp [V]
  refine ⟨SNormLESNormFDerivOfEqConst ℝ (volume : Measure V) 2, ?_⟩
  intro φ hφ hc
  simpa using eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure V) hφ hc
    (p := (2 : NNReal)) (p' := (6 : NNReal)) (by norm_num)
    (by rw [hdim]; decide) (by rw [hdim]; norm_num)

#find eLpNorm _ _ _ ≤ eLpNorm _ _ _ * eLpNorm _ _ _
#find (eLpNorm _ _ _).toReal = (∫ x, _ ∂_) ^ _
#check ENNReal.HolderTriple
#check ENNReal.HolderTriple.mk
#check Real.HolderConjugate
#check MeasureTheory.eLpNorm_mono_measure
```
