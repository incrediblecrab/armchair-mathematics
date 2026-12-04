```lean
open MeasureTheory

local notation "FluxSpace" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 2400000 in
theorem septic_shifted_flux_absorption
    {v : FluxSpace → FluxSpace} {χ k : FluxSpace → ℝ}
    (hv : Continuous v) (hχ : Continuous χ)
    (hk : Integrable k) (hk₀ : ∀ z, 0 ≤ k z)
    {E D : ℝ} (hE : 0 < E) (hD : 0 ≤ D)
    (hu : Integrable (fun y => ‖v y‖ ^ 2))
    (he : (∫ y, ‖v y‖ ^ 2) ≤ E)
    (hw : Integrable (fun y => (χ y ^ 4 * ‖v y‖) ^ 6))
    (hd : (∫ y, (χ y ^ 4 * ‖v y‖) ^ 6) ≤ D ^ 3) :
    let J := fun z : FluxSpace =>
      ∫ y : FluxSpace, ‖v (y + z)‖ * ‖v y‖ ^ 2 * χ y ^ 6
    Integrable (fun z => k z * J z) ∧
      ∀ ε : ℝ, 0 < ε →
        (∫ z, k z * J z) ≤ ε * D + (∫ z, k z) ^ 4 * E ^ 3 / ε ^ 3 := by
  classical
  let U := fun y : FluxSpace => ‖v y‖ ^ 2
  let W := fun y : FluxSpace => (χ y ^ 4 * ‖v y‖) ^ 6
  let F := fun z y : FluxSpace => ‖v (y + z)‖ * ‖v y‖ ^ 2 * χ y ^ 6
  let J := fun z : FluxSpace => ∫ y, F z y
  change Integrable (fun z => k z * J z) ∧ ∀ ε : ℝ, 0 < ε →
    (∫ z, k z * J z) ≤ ε * D + (∫ z, k z) ^ 4 * E ^ 3 / ε ^ 3
  have hU : Integrable U := hu
  have hW : Integrable W := hw
  have htr (z : FluxSpace) : Integrable (fun y => U (y + z)) := by
    first
    | exact hU.comp_add_right z
    | exact (measurePreserving_add_right volume z).integrable_comp_of_integrable hU
    | exact (measurePreserving_add_right (μ := volume) z).integrable_comp_of_integrable hU
    | exact (integrable_add_right_iff (μ := volume)).2 hU
    | exact?
  have hshift (z : FluxSpace) : (∫ y, U (y + z)) = ∫ y, U y := by
    first
    | exact integral_add_right_eq_self U z
    | exact integral_add_right_eq_self volume U z
    | simpa only [integral_add_right_eq_self]
  have hF₀ (z y : FluxSpace) : 0 ≤ F z y := by dsimp [F]; positivity
  -- Two completed squares give the weighted Hölder estimate without dividing
  -- by the sixth moment, which can vanish even when the velocity is nonzero.
  have point (z y : FluxSpace) (a b : ℝ) :
      (4 * a ^ 3 * b) * F z y ≤
        (2 * a ^ 4) * U (y + z) + a ^ 4 * U y + b ^ 4 * W y := by
    dsimp [F, U, W]
    nlinarith only
      [sq_nonneg (a ^ 2 * ‖v (y + z)‖ - a * b * ‖v y‖ ^ 2 * χ y ^ 6),
       sq_nonneg (a ^ 2 * ‖v y‖ - b ^ 2 * (χ y ^ 4 * ‖v y‖) ^ 3)]
  have major (z : FluxSpace) (a b : ℝ) :
      Integrable (fun y => (2 * a ^ 4) * U (y + z) + a ^ 4 * U y + b ^ 4 * W y) :=
    (((htr z).const_mul (2 * a ^ 4)).add (hU.const_mul (a ^ 4))).add
      (hW.const_mul (b ^ 4))
  have hF (z : FluxSpace) : Integrable (F z) := by
    have hc : Continuous (F z) := by dsimp [F]; fun_prop
    refine (major z 1 1).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro y
    rw [Real.norm_eq_abs, abs_of_nonneg (hF₀ z y)]
    linarith only [point z y 1 1, hF₀ z y]
  have weighted (z : FluxSpace) (a b : ℝ) :
      (4 * a ^ 3 * b) * J z ≤ (3 * a ^ 4) * E + b ^ 4 * D ^ 3 := by
    have h₁ := (htr z).const_mul (2 * a ^ 4)
    have h₂ := hU.const_mul (a ^ 4)
    have h₃ := hW.const_mul (b ^ 4)
    have h₁₂ : Integrable (fun y => (2 * a ^ 4) * U (y + z) + a ^ 4 * U y) :=
      h₁.add h₂
    calc
      _ = ∫ y, (4 * a ^ 3 * b) * F z y := by simp only [J, integral_const_mul]
      _ ≤ ∫ y, (2 * a ^ 4) * U (y + z) + a ^ 4 * U y + b ^ 4 * W y :=
        integral_mono ((hF z).const_mul _) (major z a b) (fun y => point z y a b)
      _ = (3 * a ^ 4) * (∫ y, U y) + b ^ 4 * (∫ y, W y) := by
        rw [integral_add h₁₂ h₃, integral_add h₁ h₂]
        simp only [integral_const_mul, hshift]
        ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
        (mul_le_mul_of_nonneg_left hd (by positivity))
  have quartic (z : FluxSpace) : J z ^ 4 ≤ E ^ 3 * D ^ 3 := by
    by_contra! h
    have hpos := mul_pos hE (sub_pos.mpr h)
    nlinarith only [weighted z (J z) E, hpos]
  have unpow {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 4 ≤ b ^ 4) : a ≤ b := by
    by_contra! hlt
    apply (not_lt_of_ge h)
    gcongr
  let B := Real.sqrt (Real.sqrt (E ^ 3 * D ^ 3))
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hB₄ : B ^ 4 = E ^ 3 * D ^ 3 := calc
    _ = (B ^ 2) ^ 2 := by ring
    _ = _ := by
      rw [show B ^ 2 = Real.sqrt (E ^ 3 * D ^ 3) from Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
  have hJB (z : FluxSpace) : J z ≤ B := unpow hB (hB₄ ▸ quartic z)
  have hJ₀ (z : FluxSpace) : 0 ≤ J z := integral_nonneg (hF₀ z)
  have hJm : AEStronglyMeasurable J volume := by
    have hc : Continuous (fun q : FluxSpace × FluxSpace => F q.1 q.2) := by
      dsimp [F]; fun_prop
    first
    | exact hc.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    | exact hc.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    | exact hc.aestronglyMeasurable.integral_prod_right'
    | exact hc.aestronglyMeasurable.integral_prod_right
    | dsimp [J, F]; fun_prop
  have hKi : Integrable (fun z => k z * J z) := by
    refine (hk.mul_const B).mono' (hk.aestronglyMeasurable.mul hJm)
      (Filter.Eventually.of_forall ?_)
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hk₀ z) (hJ₀ z))]
    exact mul_le_mul_of_nonneg_left (hJB z) (hk₀ z)
  refine ⟨hKi, ?_⟩
  intro ε hε
  let m := ∫ z, k z
  let r := m ^ 4 * E ^ 3 / ε ^ 3
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hpow : (m * B) ^ 4 ≤ (ε * D + r) ^ 4 := calc
    (m * B) ^ 4 = (ε * D) ^ 3 * r := by
      rw [mul_pow, hB₄]
      dsimp only [r]
      field_simp [hε.ne'] <;> ring
    _ ≤ (ε * D + r) ^ 3 * (ε * D + r) :=
      mul_le_mul (pow_le_pow_left₀ (mul_nonneg hε.le hD) (le_add_of_nonneg_right hr) 3)
        (le_add_of_nonneg_left (mul_nonneg hε.le hD)) hr (by positivity)
    _ = _ := by ring
  calc
    (∫ z, k z * J z) ≤ ∫ z, k z * B :=
      integral_mono hKi (hk.mul_const B) (fun z => mul_le_mul_of_nonneg_left (hJB z) (hk₀ z))
    _ = m * B := by simp only [m, integral_mul_const]
    _ ≤ ε * D + r := unpow (add_nonneg (mul_nonneg hε.le hD) hr) hpow
```
