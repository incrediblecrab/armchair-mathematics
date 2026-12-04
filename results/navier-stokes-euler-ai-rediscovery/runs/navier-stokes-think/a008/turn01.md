```lean
open ContDiff Set InnerProductSpace MeasureTheory
open scoped RealInnerProductSpace

section
local notation "V₃" => EuclideanSpace ℝ (Fin 3)

-- With χ = φ², the dissipation is that of the same cutoff velocity φ²u
-- appearing in the kinetic flux estimate. No decay of Du is needed.
set_option maxHeartbeats 2000000 in
theorem integral_cutoff_directional_dissipation
    (u : V₃ → V₃) (χ : V₃ → ℝ) (d : V₃)
    (hu : ContDiff ℝ ∞ u) (hχ : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) :
    (∫ x : V₃,
      χ x ^ 2 * ⟪u x, fderiv ℝ (fun y => fderiv ℝ u y d) x d⟫_ℝ
        + ‖fderiv ℝ (fun y => χ y • u y) x d‖ ^ 2
        - (fderiv ℝ χ x d) ^ 2 * ‖u x‖ ^ 2) = 0 := by
  let w : V₃ → V₃ := fun y => fderiv ℝ u y d
  have hDu : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  have hw : ContDiff ℝ ∞ w := by
    dsimp only [w]
    fun_prop
  let F : V₃ → ℝ := fun y => χ y * (χ y * ⟪u y, w y⟫_ℝ)
  have hF : ContDiff ℝ ∞ F := by
    dsimp only [F]
    fun_prop
  have hK : HasCompactSupport F := by
    dsimp only [F]
    first
    | exact hk.mul_right _
    | exact hk.mul_left _
    | exact hk.mul_right
    | exact hk.mul_left
    | exact?
  calc
    _ = ∫ x : V₃, fderiv ℝ F x d := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      have hc : HasDerivAt (fun s : ℝ => x + s • d) d 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) x).add
          ((hasDerivAt_id (0 : ℝ)).smul_const d)
      have line {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
          {g : V₃ → W} (hg : DifferentiableAt ℝ g x) :
          HasDerivAt (fun s : ℝ => g (x + s • d)) (fderiv ℝ g x d) 0 := by
        have hg' : DifferentiableAt ℝ g (x + (0 : ℝ) • d) := by simpa using hg
        simpa [Function.comp_def] using hg'.hasFDerivAt.comp_hasDerivAt 0 hc
      have lu := line (hu.differentiable (by simp) x)
      have lw := line (hw.differentiable (by simp) x)
      have lχ := line (hχ.differentiable (by simp) x)
      have li : HasDerivAt
          (fun s : ℝ => ⟪u (x + s • d), w (x + s • d)⟫_ℝ)
          (⟪u x, fderiv ℝ w x d⟫_ℝ + ⟪w x, w x⟫_ℝ) 0 := by
        first
        | simpa [w, add_comm, real_inner_comm] using lu.inner ℝ lw
        | simpa [w, add_comm, real_inner_comm] using lu.inner lw
      have eF := (lχ.mul (lχ.mul li)).unique (line (hF.differentiable (by simp) x))
      have hχu : ContDiff ℝ ∞ (fun y => χ y • u y) := hχ.smul hu
      have eu := (lχ.smul lu).unique (line (hχu.differentiable (by simp) x))
      simp only [zero_smul, add_zero, Pi.mul_apply] at eF eu
      rw [← eF, ← eu]
      simp only [w, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm, smul_eq_mul] <;> ring
    _ = 0 := by
      have hd : Differentiable ℝ F := hF.differentiable (by simp)
      have hi : Integrable F := hF.continuous.integrable_of_hasCompactSupport hK
      first
      | exact?
      | have hDF : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
        have hkDF : HasCompactSupport (fderiv ℝ F) := by
          first | exact hK.fderiv | exact hK.fderiv ℝ | exact?
        have hiDF : Integrable (fderiv ℝ F) :=
          hDF.continuous.integrable_of_hasCompactSupport hkDF
        have hkd : HasCompactSupport (fun x => fderiv ℝ F x d) := by
          let ev : (V₃ →L[ℝ] ℝ) → ℝ := fun A => A d
          change HasCompactSupport (ev ∘ fderiv ℝ F)
          have he : ev 0 = 0 := rfl
          first | exact hkDF.comp_left he | exact hkDF.comp_left ev he | exact?
        have hcd : Continuous (fun x => fderiv ℝ F x d) := by fun_prop
        have hid : Integrable (fun x => fderiv ℝ F x d) :=
          hcd.integrable_of_hasCompactSupport hkd
        first
        | exact?
        | have h1 : Differentiable ℝ (fun _ : V₃ => (1 : ℝ)) := by fun_prop
          have i₀ : Integrable (fun x => (1 : ℝ) * F x) := by simpa using hi
          have i₁ : Integrable (fun x => (1 : ℝ) * fderiv ℝ F x d) := by
            simpa using hid
          have i₂ : Integrable
              (fun x => fderiv ℝ (fun _ : V₃ => (1 : ℝ)) x d * F x) := by simp
          suffices h : (∫ x : V₃, (1 : ℝ) * fderiv ℝ F x d) =
              -(∫ x : V₃, fderiv ℝ (fun _ : V₃ => (1 : ℝ)) x d * F x) by
            simpa using h
          first
          | apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable <;>
              first | assumption | solve_by_elim | fun_prop
          | exact?

end
```
