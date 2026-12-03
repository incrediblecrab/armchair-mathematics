```lean
open MeasureTheory

private theorem cutoff_flux_scalar_aux {a L r s d : ℝ}
    (ha : 0 < a) (hr : 0 ≤ r) (hd : |d| ≤ L * s) :
    |2 * r ^ 3 * s ^ 2 * d| ≤
      (3 / 2 : ℝ) * a * s ^ 2 + L ^ 4 / (2 * a ^ 3) * (r ^ 2 * s) ^ 6 := by
  let y : ℝ := L * r ^ 3 * s
  have hquart : 4 * a ^ 3 * y ≤ 3 * a ^ 4 + y ^ 4 := by
    apply sub_nonneg.mp
    calc
      0 ≤ (a - y) ^ 2 * ((a + y) ^ 2 + 2 * a ^ 2) := by positivity
      _ = 3 * a ^ 4 + y ^ 4 - 4 * a ^ 3 * y := by ring
  have hp : 0 ≤ 2 * r ^ 3 * s ^ 2 := by positivity
  calc
    |2 * r ^ 3 * s ^ 2 * d| = (2 * r ^ 3 * s ^ 2) * |d| := by
      rw [abs_mul, abs_of_nonneg hp]
    _ ≤ (2 * r ^ 3 * s ^ 2) * (L * s) := mul_le_mul_of_nonneg_left hd hp
    _ = 2 * s ^ 2 * y := by dsimp only [y]; ring
    _ ≤ (3 * a ^ 4 * s ^ 2 + L ^ 4 * (r ^ 2 * s) ^ 6) / (2 * a ^ 3) := by
      apply (le_div_iff₀ (by positivity : 0 < 2 * a ^ 3)).2
      calc
        _ = s ^ 2 * (4 * a ^ 3 * y) := by ring
        _ ≤ s ^ 2 * (3 * a ^ 4 + y ^ 4) := mul_le_mul_of_nonneg_left hquart (sq_nonneg s)
        _ = _ := by dsimp only [y]; ring
    _ = _ := by field_simp [ha.ne'] <;> ring

private theorem cutoff_flux_integral_aux
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r s d : X → ℝ} {L B δ : ℝ}
    (hB : 0 < B) (hδ : 0 < δ) (hr : ∀ x, 0 ≤ r x)
    (hd : ∀ x, |d x| ≤ L * s x)
    (hU : Integrable (fun x => s x ^ 2) μ)
    (hV : Integrable (fun x => (r x ^ 2 * s x) ^ 6) μ)
    (hmeas : AEStronglyMeasurable (fun x => |2 * r x ^ 3 * s x ^ 2 * d x|) μ)
    (hlocal : (∫ x, (r x ^ 2 * s x) ^ 6 ∂μ) ≤ B ^ 3) :
    Integrable (fun x => |2 * r x ^ 3 * s x ^ 2 * d x|) μ ∧
    (∫ x, |2 * r x ^ 3 * s x ^ 2 * d x| ∂μ) ≤
      (3 / 2 : ℝ) * δ * B * (∫ x, s x ^ 2 ∂μ) + L ^ 4 / (2 * δ ^ 3) := by
  let U : X → ℝ := fun x => s x ^ 2
  let V : X → ℝ := fun x => (r x ^ 2 * s x) ^ 6
  let J : X → ℝ := fun x => |2 * r x ^ 3 * s x ^ 2 * d x|
  let a : ℝ := δ * B
  let c : ℝ := (3 / 2 : ℝ) * a
  let b : ℝ := L ^ 4 / (2 * a ^ 3)
  have ha : 0 < a := mul_pos hδ hB
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hm (x : X) : J x ≤ c * U x + b * V x :=
    cutoff_flux_scalar_aux ha (hr x) (hd x)
  have h₁ : Integrable (fun x => c * U x) μ := hU.const_mul c
  have h₂ : Integrable (fun x => b * V x) μ := hV.const_mul b
  have hJ : Integrable J μ := by
    apply (h₁.add h₂).mono' hmeas
    apply Filter.Eventually.of_forall
    intro x
    change ‖J x‖ ≤ c * U x + b * V x
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ J x from abs_nonneg _)]
    exact hm x
  have hcoef : b * B ^ 3 = L ^ 4 / (2 * δ ^ 3) := by
    dsimp only [b, a]
    field_simp [hB.ne', hδ.ne'] <;> ring
  refine ⟨hJ, ?_⟩
  calc
    (∫ x, J x ∂μ) ≤ ∫ x, (c * U x + b * V x) ∂μ :=
      integral_mono hJ (h₁.add h₂) hm
    _ = c * (∫ x, U x ∂μ) + b * (∫ x, V x ∂μ) := by
      rw [integral_add h₁ h₂]
      simp only [integral_const_mul]
    _ ≤ c * (∫ x, U x ∂μ) + b * B ^ 3 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hlocal hb)
    _ = _ := by simp only [hcoef, c, a, U, mul_assoc (3 / 2 : ℝ) δ B]

private abbrev FluxSpace := EuclideanSpace ℝ (Fin 3)

private theorem cutoff_sixth_integrable_aux {φ s : FluxSpace → ℝ}
    (hc : HasCompactSupport φ) (hφ : Continuous φ) (hs : Continuous s) :
    Integrable (fun x => (φ x ^ 2 * s x) ^ 6) := by
  have h : Continuous (fun x => (φ x ^ 2 * s x) ^ 6) :=
    ((hφ.pow 2).mul hs).pow 6
  apply h.integrable_of_hasCompactSupport
  change IsCompact (closure (Function.support (fun x => (φ x ^ 2 * s x) ^ 6)))
  apply IsCompact.of_isClosed_subset
    (show IsCompact (closure (Function.support φ)) from hc) isClosed_closure
  apply closure_mono
  intro x hx hz
  exact hx (by simp [hz])

set_option maxHeartbeats 800000 in
theorem quartic_cutoff_kinetic_flux_absorption
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : Continuous u) (hu₂ : Integrable (fun x => ‖u x‖ ^ 2))
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hφ₀ : ∀ x, 0 ≤ φ x)
    {L B δ : ℝ} (hL : 0 ≤ L) (hB : 0 < B) (hδ : 0 < δ)
    (hslope : ∀ x, ‖fderiv ℝ φ x‖ ≤ L)
    (hlocal : (∫ x, (φ x ^ 2 * ‖u x‖) ^ 6) ≤ B ^ 3) :
    Integrable (fun x => |2 * φ x ^ 3 * ‖u x‖ ^ 2 * (fderiv ℝ φ x) (u x)|) ∧
    (∫ x, |2 * φ x ^ 3 * ‖u x‖ ^ 2 * (fderiv ℝ φ x) (u x)|) ≤
      (3 / 2 : ℝ) * δ * B * (∫ x, ‖u x‖ ^ 2) + L ^ 4 / (2 * δ ^ 3) := by
  let d : FluxSpace → ℝ := fun x => (fderiv ℝ φ x) (u x)
  have hcD : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
  have hcd : Continuous d := by
    change Continuous (fun x => (fderiv ℝ φ x) (u x))
    first | exact hcD.clm_apply hu | fun_prop
  have htwo : Continuous (fun _ : FluxSpace => (2 : ℝ)) := continuous_const
  have hJ : Continuous (fun x => |2 * φ x ^ 3 * ‖u x‖ ^ 2 * d x|) :=
    (((htwo.mul (hφ.continuous.pow 3)).mul (hu.norm.pow 2)).mul hcd).abs
  apply cutoff_flux_integral_aux (μ := volume) (r := φ) (s := fun x => ‖u x‖)
    (d := d) (L := L) (B := B) (δ := δ) hB hδ hφ₀ _ hu₂
    (cutoff_sixth_integrable_aux hc hφ.continuous hu.norm) hJ.aestronglyMeasurable hlocal
  intro x
  change |(fderiv ℝ φ x) (u x)| ≤ L * ‖u x‖
  simpa only [Real.norm_eq_abs] using
    ((fderiv ℝ φ x).le_opNorm (u x)).trans
      (mul_le_mul_of_nonneg_right (hslope x) (norm_nonneg (u x)))
```
