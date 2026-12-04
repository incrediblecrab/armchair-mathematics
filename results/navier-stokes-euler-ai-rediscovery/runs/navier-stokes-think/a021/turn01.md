```lean
open Set MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace Laplacian Interval

local notation "V₃" => EuclideanSpace ℝ (Fin 3)

/-- On a closed vortex line of a shrinking profile, translation, dilation,
convection and pressure all have zero net circulation. Thus a nonzero viscous
circulation rules out this profile at arbitrarily small scales for a fixed
admissible force, even with scale-dependent centers, drifts and pressures. -/
theorem shrinking_profile_vortex_loop_bound
    {f : V₃ → ℝ → V₃} (hf : AdmissibleForce f) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (U : V₃ → V₃) (q : V₃ → ℝ) (γ : ℝ → V₃)
        (c b : V₃) (ν k r t : ℝ),
        ContDiff ℝ 1 U → ContDiff ℝ 1 q → ContDiff ℝ 1 γ →
        γ 1 = γ 0 → 0 ≤ r → 0 ≤ t →
        (∀ s e, ⟪fderiv ℝ U (γ s) e, deriv γ s⟫_ℝ =
          ⟪e, fderiv ℝ U (γ s) (deriv γ s)⟫_ℝ) →
        (∀ y, k • U y + fderiv ℝ U y (k • y + U y + b) =
          ν • Δ U y - gradient q y + r ^ 3 • f (c + r • y) t) →
        |∫ s in (0 : ℝ)..1, ⟪ν • Δ U (γ s), deriv γ s⟫_ℝ| ≤
          r ^ 3 * C * ∫ s in (0 : ℝ)..1, ‖deriv γ s‖ := by
  obtain ⟨C, hC⟩ := hf.decay 0 0
  have hbound (x : V₃) (t : ℝ) (ht : 0 ≤ t) : ‖f x t‖ ≤ C := by
    simpa using hC x t ht
  refine ⟨C, (norm_nonneg _).trans (hbound 0 0 le_rfl), ?_⟩
  intro U q γ c b ν k r t hU hq hγ hclosed hr ht hω hbal
  let W : ℝ → V₃ := fun s => U (γ s)
  let A : ℝ → V₃ := fun s => k • γ s + b + (1 / 2 : ℝ) • W s
  let H : ℝ → ℝ := fun s => ⟪A s, W s⟫_ℝ + q (γ s)
  let G : ℝ → ℝ := fun s => ⟪r ^ 3 • f (c + r • γ s) t, deriv γ s⟫_ℝ
  have hH : ContDiff ℝ 1 H := by
    dsimp only [H, A, W]
    fun_prop
  have hdH : Continuous (deriv H) := by
    first | exact hH.continuous_deriv (by norm_num) | exact (contDiff_one_iff_deriv.mp hH).2
  have hdγ : Continuous (deriv γ) := by
    first | exact hγ.continuous_deriv (by norm_num) | exact (contDiff_one_iff_deriv.mp hγ).2
  have hfc : Continuous (fun s => f (c + r • γ s) t) :=
    (force_slice_continuous hf ht).comp (continuous_const.add (hγ.continuous.const_smul r))
  have hG : Continuous G := by
    dsimp only [G]
    fun_prop
  have hgrad (x z : V₃) : fderiv ℝ q x z = ⟪gradient q x, z⟫_ℝ := by
    change (fderiv ℝ q x) z =
      ((toDual ℝ V₃) ((toDual ℝ V₃).symm (fderiv ℝ q x))) z
    simp
  have hid : (fun s => ⟪ν • Δ U (γ s), deriv γ s⟫_ℝ) =
      fun s => deriv H s - G s := by
    funext s
    let d := fderiv ℝ U (γ s) (deriv γ s)
    have hg := (hγ.differentiable (by norm_num) s).hasDerivAt
    have hw : HasDerivAt W d s :=
      (hU.differentiable (by norm_num) (γ s)).hasFDerivAt.comp_hasDerivAt s hg
    have ha : HasDerivAt A (k • deriv γ s + (1 / 2 : ℝ) • d) s := by
      simpa only [A, add_zero] using
        (((hg.const_smul k).add (hasDerivAt_const s b)).add (hw.const_smul (1 / 2 : ℝ)))
    have hi : HasDerivAt (fun u => ⟪A u, W u⟫_ℝ)
        (⟪A s, d⟫_ℝ + ⟪k • deriv γ s + (1 / 2 : ℝ) • d, W s⟫_ℝ) s := by
      first
      | simpa only [add_comm] using ha.inner ℝ hw
      | simpa only [add_comm] using ha.inner hw
    have hp := (hq.differentiable (by norm_num) (γ s)).hasFDerivAt.comp_hasDerivAt s hg
    have hder : deriv H s = _ := (hi.add hp).deriv
    rw [hder]
    have hb := congrArg (fun z : V₃ => ⟪z, deriv γ s⟫_ℝ) (hbal (γ s))
    simp only [A, W, G, d, inner_add_left, inner_sub_left, real_inner_smul_left,
      hω s, hgrad, real_inner_comm (deriv γ s) (U (γ s)),
      real_inner_comm (fderiv ℝ U (γ s) (deriv γ s)) (U (γ s))] at hb ⊢
    linarith only [hb]
  have hzero : (∫ s in (0 : ℝ)..1, deriv H s) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => (hH.differentiable (by norm_num) s).hasDerivAt)
      (hdH.intervalIntegrable 0 1)]
    simp only [H, A, W, hclosed, sub_self]
  calc
    |∫ s in (0 : ℝ)..1, ⟪ν • Δ U (γ s), deriv γ s⟫_ℝ| =
        |∫ s in (0 : ℝ)..1, G s| := by
          rw [hid, intervalIntegral.integral_sub (hdH.intervalIntegrable 0 1)
            (hG.intervalIntegrable 0 1), hzero, zero_sub, abs_neg]
    _ ≤ ∫ s in (0 : ℝ)..1, ‖G s‖ := by
      simpa only [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm (f := G) (by norm_num : (0 : ℝ) ≤ 1))
    _ ≤ ∫ s in (0 : ℝ)..1, r ^ 3 * C * ‖deriv γ s‖ := by
      apply intervalIntegral.integral_mono_on (by norm_num) (hG.norm.intervalIntegrable 0 1)
        ((continuous_const.mul hdγ.norm).intervalIntegrable 0 1)
      intro s _
      calc
        ‖G s‖ ≤ ‖r ^ 3 • f (c + r • γ s) t‖ * ‖deriv γ s‖ := by
          simpa only [G, Real.norm_eq_abs] using
            abs_real_inner_le_norm (r ^ 3 • f (c + r • γ s) t) (deriv γ s)
        _ ≤ _ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr 3)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hbound _ t ht) (pow_nonneg hr 3)) (norm_nonneg _)
    _ = _ := by rw [intervalIntegral.integral_const_mul]
```
