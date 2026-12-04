```lean
open Complex Filter Set Topology in
theorem hardy_simple_root_iff
    {H a : ℝ → ℝ} {t : ℝ}
    (hH : DifferentiableAt ℝ H t) (ha : ContinuousAt a t) (ha₀ : a t ≠ 0)
    (hmod : ∀ᶠ x in 𝓝 t, |H x| = a x * ‖riemannZeta ⟨1 / 2, x⟩‖) :
    (H t = 0 ∧ deriv H t ≠ 0) ↔
      (IsNontrivialZero ⟨1 / 2, t⟩ ∧
        analyticOrderAt riemannZeta ⟨1 / 2, t⟩ = 1) := by
  let L (x : ℝ) : ℂ := ⟨1 / 2, x⟩
  change ∀ᶠ x in 𝓝 t, |H x| = a x * ‖riemannZeta (L x)‖ at hmod
  change _ ↔ IsNontrivialZero (L t) ∧ analyticOrderAt riemannZeta (L t) = 1
  have hL : ContinuousAt L t := by
    first
    | dsimp only [L]; fun_prop
    | have he : L = fun x : ℝ => ((1 / 2 : ℝ) : ℂ) + (x : ℂ) * I := by
        funext x
        apply Complex.ext <;> simp [L, Complex.mul_re, Complex.mul_im]
      rw [he]
      fun_prop
  have hne : L t ≠ 1 := by
    intro h
    have he := congrArg Complex.re h
    norm_num [L] at he
  have hζ : AnalyticAt ℂ riemannZeta (L t) := by
    first
    | exact analyticAt_riemannZeta hne
    | have hs : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
      have hm : L t ∈ ({1}ᶜ : Set ℂ) := by simpa using hne
      have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) := by
        intro z hz
        exact (differentiableAt_riemannZeta (by simpa using hz)).differentiableWithinAt
      first
      | exact hd.analyticAt (hs.mem_nhds hm)
      | exact hd.analyticOnNhd hs _ hm
    | exact?
  have hzero : H t = 0 ↔ riemannZeta (L t) = 0 := by
    have he := hmod.self_of_nhds
    constructor
    · intro h
      have hp : a t * ‖riemannZeta (L t)‖ = 0 := by simpa [h] using he.symm
      exact norm_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left ha₀)
    · intro h
      exact abs_eq_zero.mp (by simpa [h] using he)
  by_cases h₀ : H t = 0
  case neg =>
    exact iff_of_false (fun h => h₀ h.1) (fun h => h₀ (hzero.mpr h.1.1))
  have hz := hzero.mp h₀
  have hn : IsNontrivialZero (L t) := ⟨hz, by norm_num [L], by norm_num [L]⟩
  suffices hs : deriv H t ≠ 0 ↔ analyticOrderAt riemannZeta (L t) = 1 from
    ⟨fun h => ⟨hn, hs.mp h.2⟩, fun h => ⟨h₀, hs.mpr h.2⟩⟩
  cases ho : analyticOrderAt riemannZeta (L t) using ENat.recTopCoe with
  | top =>
    have hv : ∀ᶠ z in 𝓝 (L t), riemannZeta z = 0 := by
      first
      | exact analyticOrderAt_eq_top.mp ho
      | exact hζ.analyticOrderAt_eq_top.mp ho
      | exact (analyticOrderAt_eq_top hζ).mp ho
      | exact?
    have hloc : H =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
      filter_upwards [hmod, hL.tendsto.eventually hv] with x hx hzx
      exact abs_eq_zero.mp (by simpa [hzx] using hx)
    have hd : deriv H t = 0 := by simpa using hloc.deriv_eq
    simp [hd]
  | coe n =>
    obtain ⟨g, hg, hg₀, hfac⟩ :
        ∃ g : ℂ → ℂ, AnalyticAt ℂ g (L t) ∧ g (L t) ≠ 0 ∧
          ∀ᶠ z in 𝓝 (L t), riemannZeta z = (z - L t) ^ n • g z := by
      first
      | exact hζ.analyticOrderAt_eq_natCast.mp ho
      | exact (hζ.analyticOrderAt_eq_natCast n).mp ho
      | exact (analyticOrderAt_eq_natCast hζ).mp ho
      | exact?
    cases n with
    | zero =>
      have he := hfac.self_of_nhds
      exact (hg₀ (by simpa [hz] using he.symm)).elim
    | succ k =>
      have hdlim : Tendsto (fun x => ‖slope H t x‖) (𝓝[≠] t) (𝓝 ‖deriv H t‖) :=
        (hasDerivAt_iff_tendsto_slope.mp hH.hasDerivAt).norm
      have hgL : ContinuousAt (fun x => g (L x)) t := hg.continuousAt.comp hL
      have hc : ContinuousAt
          (fun x : ℝ => |x - t| ^ k * (a x * ‖g (L x)‖)) t :=
        (show ContinuousAt (fun x : ℝ => |x - t| ^ k) t by fun_prop).mul
          (ha.mul hgL.norm)
      have hslope : (fun x => ‖slope H t x‖) =ᶠ[𝓝[≠] t]
          (fun x => |x - t| ^ k * (a x * ‖g (L x)‖)) := by
        have hxt : ∀ᶠ x in 𝓝[≠] t, x ≠ t := self_mem_nhdsWithin
        filter_upwards [hmod.filter_mono nhdsWithin_le_nhds,
          (hL.tendsto.eventually hfac).filter_mono nhdsWithin_le_nhds, hxt]
          with x hx hxg hnx
        have hdiff : L x - L t = ((x - t : ℝ) : ℂ) * I := by
          apply Complex.ext <;> simp [L, Complex.mul_re, Complex.mul_im]
        have hnorm : ‖L x - L t‖ = |x - t| := by
          rw [hdiff, norm_mul]
          generalize x - t = u
          simp [Real.norm_eq_abs]
        have hval : |H x| = |x - t| ^ (k + 1) * (a x * ‖g (L x)‖) := by
          rw [hx, hxg, norm_smul, norm_pow, hnorm]
          ring
        have hden : |x - t| ≠ 0 := (abs_pos.mpr (sub_ne_zero.mpr hnx)).ne'
        change ‖slope H t x‖ = |x - t| ^ k * (a x * ‖g (L x)‖)
        rw [slope_def_field, h₀, sub_zero, Real.norm_eq_abs, abs_div, hval, pow_succ]
        field_simp [hden] <;> ring
      have he : ‖deriv H t‖ = |t - t| ^ k * (a t * ‖g (L t)‖) :=
        tendsto_nhds_unique (hdlim.congr' hslope) (hc.tendsto.mono_left nhdsWithin_le_nhds)
      cases k with
      | zero =>
        have hd : deriv H t ≠ 0 := by
          intro h
          have hp : a t * ‖g (L t)‖ = 0 := by simpa [h] using he.symm
          exact hg₀ (norm_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left ha₀))
        exact iff_of_true hd (by simp)
      | succ j =>
        have hd : deriv H t = 0 := norm_eq_zero.mp (by simpa using he)
        apply iff_of_false (fun h => h hd)
        change (↑(j.succ.succ) : ℕ∞) ≠ ↑(1 : ℕ)
        exact_mod_cast (show j.succ.succ ≠ 1 by omega)
```
