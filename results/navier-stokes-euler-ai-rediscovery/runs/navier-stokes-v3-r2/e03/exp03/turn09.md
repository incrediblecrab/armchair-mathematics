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

private theorem strain_holder_exponents {a b d : NNReal}
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) (h : a⁻¹ + b⁻¹ = d⁻¹) :
    ENNReal.HolderTriple (a : ENNReal) (b : ENNReal) (d : ENNReal) := by
  constructor
  simpa only [ENNReal.coe_add, ENNReal.coe_inv ha, ENNReal.coe_inv hb,
    ENNReal.coe_inv hd] using congrArg (fun x : NNReal => (x : ENNReal)) h

-- Taking μ to be volume restricted to a ball uses only the potential on that ball.
private theorem strain_local_potential_bound :
    ∃ C : NNReal, ∀ (μ : Measure V), μ ≤ volume → ∀ q φ : V → ℝ,
      ContDiff ℝ 1 φ → HasCompactSupport φ →
      eLpNorm (q • (φ • φ)) 1 μ ≤
        (eLpNorm q ((3 / 2 : NNReal) : ENNReal) μ * (C : ENNReal) ^ 2) *
          eLpNorm (fderiv ℝ φ) 2 volume ^ 2 := by
  obtain ⟨C, hC⟩ := strain_sobolev
  refine ⟨C, ?_⟩
  intro μ hμ q φ hφ hc
  letI : ENNReal.HolderTriple 6 6 3 := by
    simpa using strain_holder_exponents (a := 6) (b := 6) (d := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  letI : ENNReal.HolderTriple ((3 / 2 : NNReal) : ENNReal) 3 1 := by
    simpa using strain_holder_exponents (a := 3 / 2) (b := 3) (d := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hs := (eLpNorm_mono_measure (p := 6) φ hμ).trans (hC φ hφ hc)
  have hh := eLpNorm_smul_le_mul_eLpNorm_of_pos (μ := μ) (φ := φ) (f := φ)
    (p := 6) (q := 6) (r := 3) (by norm_num)
  calc
    _ ≤ eLpNorm q ((3 / 2 : NNReal) : ENNReal) μ * eLpNorm (φ • φ) 3 μ :=
      eLpNorm_smul_le_mul_eLpNorm_of_pos (by norm_num)
    _ ≤ eLpNorm q ((3 / 2 : NNReal) : ENNReal) μ *
          (eLpNorm φ 6 μ * eLpNorm φ 6 μ) := mul_le_mul_left' hh _
    _ ≤ eLpNorm q ((3 / 2 : NNReal) : ENNReal) μ *
          (((C : ENNReal) * eLpNorm (fderiv ℝ φ) 2 volume) *
            ((C : ENNReal) * eLpNorm (fderiv ℝ φ) 2 volume)) :=
      mul_le_mul_left' (mul_le_mul' hs hs) _
    _ = _ := by simp only [pow_two]; ac_rfl
```
