```lean
open Set InnerProductSpace
open scoped RealInnerProductSpace

/-- A force-scale obstruction for a shrinking radial swirl
`U(y) = b(|y|²) (-y₂, y₁, 0)`. Here `b, b₁, b₂` are the radial coefficient
and its first two derivatives at `R²`. The last hypothesis is the tangential
momentum balance on the equatorial circle, allowing arbitrary dilation and
translation rates. At a positive maximum of `s ↦ s * b(s)`, no admissible
force can sustain this balance at arbitrarily small scales. -/
theorem radial_swirl_peak_force_floor
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : AdmissibleForce f) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (t ν r R b b₁ b₂ a d₁ d₂ : ℝ)
        (γ τ : ℝ → EuclideanSpace ℝ (Fin 3))
        (p : EuclideanSpace ℝ (Fin 3) → ℝ),
        0 ≤ t → 0 < ν → 0 < r → 0 < R →
        b + R ^ 2 * b₁ = 0 → 2 * b₁ + R ^ 2 * b₂ ≤ 0 →
        γ 0 = γ (2 * Real.pi) →
        (∀ s, HasDerivAt γ ((r * R) • τ s) s) →
        (∀ s, ‖τ s‖ ≤ 1) →
        (∀ s, DifferentiableAt ℝ p (γ s)) →
        (∀ s, r ^ 3 * (fderiv ℝ p (γ s) (τ s) - ⟪f (γ s) t, τ s⟫_ℝ) =
          R * (ν * (4 * R ^ 2 * b₂ + 10 * b₁) - 2 * a * (b + R ^ 2 * b₁)) -
            (b + 2 * R ^ 2 * b₁) * (d₁ * Real.cos s + d₂ * Real.sin s)) →
        2 * ν * b ≤ -ν * R ^ 2 * (4 * R ^ 2 * b₂ + 10 * b₁) ∧
          -ν * R ^ 2 * (4 * R ^ 2 * b₂ + 10 * b₁) ≤ C * R * r ^ 3 := by
  obtain ⟨C, hC⟩ := hf.decay 0 0
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro t ν r R b b₁ b₂ a d₁ d₂ γ τ p ht hν hr hR hcrit hconc
    hclosed hγ hτ hp hmom
  have hvisc : R ^ 2 * (4 * R ^ 2 * b₂ + 10 * b₁) ≤ -(2 * b) := by
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg R) hconc, hcrit]
  refine ⟨by nlinarith only [mul_le_mul_of_nonneg_left hvisc hν.le], ?_⟩
  let k := R * (b + 2 * R ^ 2 * b₁)
  let H : ℝ → ℝ := fun s =>
    r ^ 2 * p (γ s) + k * (d₁ * Real.sin s - d₂ * Real.cos s)
  have hH (s : ℝ) : HasDerivAt H
      (ν * (R ^ 2 * (4 * R ^ 2 * b₂ + 10 * b₁)) +
        (r ^ 3 * R) * ⟪f (γ s) t, τ s⟫_ℝ) s := by
    have hpc : HasDerivAt (fun z => p (γ z))
        ((r * R) * fderiv ℝ p (γ s) (τ s)) s := by
      simpa [Function.comp_def, smul_eq_mul] using
        (hp s).hasFDerivAt.comp_hasDerivAt s (hγ s)
    have htr := (((Real.hasDerivAt_sin s).const_mul d₁).sub
      ((Real.hasDerivAt_cos s).const_mul d₂)).const_mul k
    have hj := hmom s
    rw [hcrit] at hj
    have hmul := congrArg (fun z : ℝ => R * z) hj
    dsimp only at hmul
    convert (hpc.const_mul (r ^ 2)).add htr using 1 <;> first
      | rfl
      | (dsimp only [k]; nlinarith only [hmul])
  have hends : H 0 = H (2 * Real.pi) := by
    simp [H, hclosed, Real.sin_two_pi, Real.cos_two_pi]
  have hcont : ContinuousOn H (Icc 0 (2 * Real.pi)) :=
    fun s _ => (hH s).continuousAt.continuousWithinAt
  have hperiod : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨s, _, hs⟩ : ∃ s ∈ Ioo 0 (2 * Real.pi), deriv H s = 0 := by
    first
    | exact exists_deriv_eq_zero hperiod hcont hends
    | exact exists_deriv_eq_zero H hperiod hcont hends
    | obtain ⟨s, hs, he⟩ := exists_deriv_eq_slope H hperiod hcont
        (fun z _ => (hH z).differentiableAt.differentiableWithinAt)
      exact ⟨s, hs, by simpa [← hends] using he⟩
  rw [(hH s).deriv] at hs
  have hf₀ : ‖(↿f) (γ s, t)‖ ≤ C := by simpa using hC (γ s) t ht
  have hf₁ : ‖f (γ s) t‖ ≤ max C 0 := hf₀.trans (le_max_left _ _)
  have htan : ⟪f (γ s) t, τ s⟫_ℝ ≤ max C 0 := calc
    _ ≤ ‖f (γ s) t‖ * ‖τ s‖ := real_inner_le_norm _ _
    _ ≤ ‖f (γ s) t‖ * 1 := mul_le_mul_of_nonneg_left (hτ s) (norm_nonneg _)
    _ ≤ max C 0 := by simpa only [mul_one] using hf₁
  nlinarith only [hs, mul_le_mul_of_nonneg_left htan (show 0 ≤ r ^ 3 * R by positivity)]
```
