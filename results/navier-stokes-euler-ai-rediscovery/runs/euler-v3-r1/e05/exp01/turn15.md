```lean
namespace SwirlFeedback

noncomputable def primitive (f : ℝ → ℝ) (s : ℝ) := ∫ y in 0..s, f y

theorem primitive_hasDerivAt {f : ℝ → ℝ} (cf : Continuous f) (s : ℝ) :
    HasDerivAt (primitive f) (f s) s :=
  intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 s)
    cf.stronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt

-- V'(0) = 1, V'(h) = 0 and zero vertical mean leave exactly the
-- equatorial radial profile in the column integral of azimuthal vorticity.
theorem column_moment {V V₁ V₂ : ℝ → ℝ} {h : ℝ}
    (cV : ContinuousOn V (uIcc 0 h)) (c₂ : ContinuousOn V₂ (uIcc 0 h))
    (d₁ : ∀ z ∈ uIcc 0 h, HasDerivAt V₁ (V₂ z) z)
    (bottom : V₁ 0 = 1) (top : V₁ h = 0) (mean : (∫ z in 0..h, V z) = 0)
    (w H D : ℝ) :
    (∫ z in 0..h, w * (-H * V₂ z - D * V z)) = w * H := by
  have iv : (∫ z in 0..h, V₂ z) = -1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d₁ c₂.intervalIntegrable, top, bottom]
    ring
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (f := fun z => -H * V₂ z) (g := fun z => D * V z)
      ((continuousOn_const.mul c₂).intervalIntegrable)
      ((continuousOn_const.mul cV).intervalIntegrable),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, iv, mean]
  ring

-- The swirl need not be constant on the packet: G(r) may rise and fall.
-- H = σ G' is invisible to every weight, including on the transition layers.
theorem all_weights_zero {V V₁ V₂ G G₁ : ℝ → ℝ} {a b h : ℝ}
    (cV : ContinuousOn V (uIcc 0 h)) (c₂ : ContinuousOn V₂ (uIcc 0 h))
    (d₁ : ∀ z ∈ uIcc 0 h, HasDerivAt V₁ (V₂ z) z)
    (bottom : V₁ 0 = 1) (top : V₁ h = 0) (mean : (∫ z in 0..h, V z) = 0)
    (dG : ∀ r ∈ uIcc a b, HasDerivAt G (G₁ r) r)
    (c₁ : ContinuousOn G₁ (uIcc a b)) (ends : G a = G b)
    (σ : ℝ) (D : ℝ → ℝ) {f : ℝ → ℝ} (cf : Continuous f) :
    (∫ r in a..b, ∫ z in 0..h, f (G r) * (-(σ * G₁ r) * V₂ z - D r * V z)) = 0 := by
  have cG : ContinuousOn G (uIcc a b) := fun r hr => (dG r hr).continuousAt.continuousWithinAt
  have chain (r : ℝ) (hr : r ∈ uIcc a b) :
      HasDerivAt (fun s => primitive f (G s)) (f (G r) * G₁ r) r :=
    (primitive_hasDerivAt cf _).comp r (dG r hr)
  have flux := intervalIntegral.integral_eq_sub_of_hasDerivAt chain
    (((cf.comp_continuousOn cG).mul c₁).intervalIntegrable (μ := volume))
  calc
    _ = ∫ r in a..b, σ * (f (G r) * G₁ r) := by
      apply intervalIntegral.integral_congr
      intro r _
      change (∫ z in 0..h, f (G r) * (-(σ * G₁ r) * V₂ z - D r * V z)) = _
      rw [column_moment cV c₂ d₁ bottom top mean]
      ring
    _ = 0 := by
      rw [intervalIntegral.integral_const_mul, flux, ends, sub_self, mul_zero]

noncomputable def F (f : ℝ → ℝ) := primitive (fun y => 2 * y * f y)

-- U(r,0) = -σ G'(r) makes Γ_t = σ (G')² on the equator.
theorem flux_density_rate {f G : ℝ → ℝ} {t r σ d : ℝ}
    (cf : Continuous f) (dt : HasDerivAt G (σ * d ^ 2) t) :
    HasDerivAt (fun s => F f (G s) / r ^ 3)
      (σ * (2 * G t * f (G t) * d ^ 2 / r ^ 3)) t := by
  have c : Continuous (fun y : ℝ => 2 * y * f y) := by fun_prop
  have hd : HasDerivAt (fun s => F f (G s) / r ^ 3)
      ((2 * G t * f (G t) * (σ * d ^ 2)) / r ^ 3) t :=
    ((primitive_hasDerivAt c _).comp t dt).div_const _
  convert hd using 1 <;> ring

end SwirlFeedback
```
