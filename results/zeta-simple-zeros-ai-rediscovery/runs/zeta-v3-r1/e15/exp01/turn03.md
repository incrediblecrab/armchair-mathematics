```lean
namespace BoundaryPencil

open Filter Topology
noncomputable section

def pencil (a b : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  a * F z - Complex.I * b * deriv F z

def jet (n : ℕ) (r : ℂ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((n : ℂ) + 1) * g z + (z - r) * deriv g z

def unitFactor (a b : ℝ) (n : ℕ) (r : ℂ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  a * (z - r) * g z - Complex.I * b * jet n r g z

theorem derivative_germ {F g : ℂ → ℂ} {r : ℂ} (n : ℕ)
    (hg : AnalyticAt ℂ g r)
    (hf : F =ᶠ[𝓝 r] fun z => (z-r)^(n+1) * g z) :
    deriv F =ᶠ[𝓝 r] fun z => (z-r)^n * jet n r g z := by
  apply hf.deriv.trans
  filter_upwards [hg.eventually_analyticAt] with z hz
  have ht : HasDerivAt (fun w : ℂ => w-r) 1 z := by
    simpa using (hasDerivAt_id z).sub_const r
  calc
    _ = _ := ((ht.pow (n+1)).mul hz.differentiableAt.hasDerivAt).deriv
    _ = _ := by simp [jet, pow_succ] <;> ring

private theorem analytic_jet {g : ℂ → ℂ} {r : ℂ} (n : ℕ)
    (hg : AnalyticAt ℂ g r) : AnalyticAt ℂ (jet n r g) r := by
  have ht : AnalyticAt ℂ (fun z : ℂ => z-r) r := analyticAt_id.sub analyticAt_const
  have hc : AnalyticAt ℂ (fun _ : ℂ => (n : ℂ)+1) r := analyticAt_const
  exact (hc.mul hg).add (ht.mul hg.deriv)

theorem one_root_factor {F g : ℂ → ℂ} {r : ℂ} (a b : ℝ) (hb : b ≠ 0)
    (n : ℕ) (hg : AnalyticAt ℂ g r) (hg₀ : g r ≠ 0)
    (hf : F =ᶠ[𝓝 r] fun z => (z-r)^(n+1) * g z) :
    AnalyticAt ℂ (unitFactor a b n r g) r ∧
    unitFactor a b n r g r ≠ 0 ∧
    pencil a b F =ᶠ[𝓝 r] fun z => (z-r)^n * unitFactor a b n r g z := by
  have ht : AnalyticAt ℂ (fun z : ℂ => z-r) r := analyticAt_id.sub analyticAt_const
  have ha : AnalyticAt ℂ (fun _ : ℂ => (a : ℂ)) r := analyticAt_const
  have hi : AnalyticAt ℂ (fun _ : ℂ => Complex.I * (b : ℂ)) r := analyticAt_const
  have hn : (n : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  refine ⟨((ha.mul ht).mul hg).sub (hi.mul (analytic_jet n hg)), ?_, ?_⟩
  · simp [unitFactor, jet, Complex.I_ne_zero, hb', hn, hg₀]
  · filter_upwards [hf, derivative_germ n hg hf] with z hz hd
    simp only [pencil, hz, hd, unitFactor, pow_succ]
    ring

theorem pencil_order {F : ℂ → ℂ} {r : ℂ} (a b : ℝ) (hb : b ≠ 0)
    (n : ℕ) (hF : AnalyticAt ℂ F r)
    (hm : analyticOrderAt F r = ((n+1 : ℕ) : ℕ∞)) :
    analyticOrderAt (pencil a b F) r = (n : ℕ∞) := by
  obtain ⟨g, hg, hg₀, hf⟩ := hF.analyticOrderAt_eq_natCast.mp hm
  simp only [smul_eq_mul] at hf
  obtain ⟨hH, hH₀, he⟩ := one_root_factor a b hb n hg hg₀ hf
  have ht : AnalyticAt ℂ (fun z : ℂ => z-r) r := analyticAt_id.sub analyticAt_const
  have hE := (((ht.pow n).mul hH).congr he.symm)
  apply hE.analyticOrderAt_eq_natCast.mpr
  refine ⟨unitFactor a b n r g, hH, hH₀, ?_⟩
  filter_upwards [he] with z hz
  simpa only [smul_eq_mul] using hz

theorem scaled_logDeriv_germ {F : ℂ → ℂ} {r : ℂ} (n : ℕ)
    (hF : AnalyticAt ℂ F r) (hm : analyticOrderAt F r = ((n+1 : ℕ) : ℕ∞)) :
    ∃ J : ℂ → ℂ, AnalyticAt ℂ J r ∧ J r = (n : ℂ) + 1 ∧
      ∀ᶠ z in 𝓝 r, z ≠ r → (z-r) * (deriv F z / F z) = J z := by
  obtain ⟨g, hg, h₀, hf⟩ := hF.analyticOrderAt_eq_natCast.mp hm
  simp only [smul_eq_mul] at hf
  refine ⟨fun z => jet n r g z / g z, (analytic_jet n hg).div hg h₀, ?_, ?_⟩
  · simp [jet, h₀]
  · have hn : ∀ᶠ z in 𝓝 r, g z ≠ 0 :=
      hg.continuousAt.tendsto.eventually
        (show {w : ℂ | w ≠ 0} ∈ 𝓝 (g r) from isOpen_compl_singleton.mem_nhds h₀)
    filter_upwards [hf, derivative_germ n hg hf, hn] with z hv hd hu
    intro hz
    have ht := sub_ne_zero.mpr hz
    rw [hd, hv, pow_succ]
    field_simp [ht, hu, pow_ne_zero n ht] <;> ring

private theorem unit_log {H : ℂ → ℂ} {r : ℂ}
    (hH : AnalyticAt ℂ H r) (h₀ : H r ≠ 0) :
    ∃ L : ℂ → ℂ, ∀ᶠ z in 𝓝 r, ContinuousAt L z ∧ Complex.exp (L z) = H z := by
  let Q := fun z => H z / H r
  have hc : ContinuousAt Q r := hH.continuousAt.div_const _
  have hQr : Q r = 1 := div_self h₀
  have hs : ∀ᶠ z in 𝓝 r, Q z ∈ Complex.slitPlane := by
    apply hc.tendsto.eventually
    rw [hQr]
    exact Complex.isOpen_slitPlane.mem_nhds (by simp [Complex.slitPlane])
  refine ⟨fun z => Complex.log (Q z) + Complex.log (H r), ?_⟩
  filter_upwards [hH.eventually_analyticAt, hs] with z hz hq
  have hq₀ : Q z ≠ 0 := by
    intro he
    simp [he, Complex.slitPlane] at hq
  have hlog : ContinuousAt Complex.log (Q z) := by
    first
    | exact (Complex.hasDerivAt_log hq).continuousAt
    | exact (Complex.differentiableAt_log hq).continuousAt
    | exact Complex.continuousAt_clog hq
    | exact continuousAt_clog hq
    | exact Complex.continuousOn_log.continuousAt (Complex.isOpen_slitPlane.mem_nhds hq)
    | solve | fun_prop (disch := assumption)
    | exact?
  refine ⟨(hlog.comp (hz.continuousAt.div_const _)).add continuousAt_const, ?_⟩
  rw [Complex.exp_add, Complex.exp_log hq₀, Complex.exp_log h₀]
  exact div_mul_cancel₀ _ h₀

def arc (r : ℂ) (δ t : ℝ) : ℂ :=
  r + (δ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)

private def arcLog (L : ℂ → ℂ) (n : ℕ) (r : ℂ) (δ t : ℝ) : ℂ :=
  (n : ℂ) * ((Real.log δ : ℂ) + (t : ℂ) * Complex.I) + L (arc r δ t)

theorem upper_detour {E H : ℂ → ℂ} {r : ℂ} (n : ℕ)
    (hH : AnalyticAt ℂ H r) (h₀ : H r ≠ 0)
    (he : E =ᶠ[𝓝 r] fun z => (z-r)^n * H z) :
    ∃ l : ℝ → ℝ → ℂ,
      (∀ᶠ δ in 𝓝[>] (0 : ℝ), Continuous (l δ) ∧
        ∀ t, Complex.exp (l δ t) = E (arc r δ t)) ∧
      Tendsto (fun δ => (l δ 0).im - (l δ Real.pi).im)
        (𝓝[>] 0) (𝓝 (-((n : ℝ)*Real.pi))) := by
  obtain ⟨L, hL⟩ := unit_log hH h₀
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp
    (show {z : ℂ | E z = (z-r)^n * H z ∧ ContinuousAt L z ∧ Complex.exp (L z) = H z}
      ∈ 𝓝 r from he.and hL)
  refine ⟨arcLog L n r, ?_, ?_⟩
  · have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    have hl : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < d :=
      (gt_mem_nhds hd).filter_mono nhdsWithin_le_nhds
    filter_upwards [hp, hl] with δ hδ hδd
    have hdarc (t : ℝ) : dist (arc r δ t) r = δ := by
      simp [arc, dist_eq_norm, Complex.norm_exp, Complex.mul_re, Real.norm_eq_abs, abs_of_pos hδ]
    have hh (t : ℝ) := hball (show arc r δ t ∈ Metric.ball r d by
      rw [Metric.mem_ball, hdarc]; exact hδd)
    have hpath : Continuous (arc r δ) := by unfold arc; fun_prop
    have hLc : Continuous (fun t => L (arc r δ t)) :=
      continuous_iff_continuousAt.mpr fun t => (hh t).2.1.comp hpath.continuousAt
    constructor
    · exact (continuous_const.mul (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))).add hLc
    · intro t
      unfold arcLog
      rw [Complex.exp_add, Complex.exp_nat_mul, Complex.exp_add, ← Complex.ofReal_exp,
        Real.exp_log hδ, (hh t).2.2, (hh t).1]
      simp [arc]
  · have hl (t : ℝ) : Tendsto (fun δ : ℝ => (L (arc r δ t)).im)
        (𝓝[>] 0) (𝓝 (L r).im) := by
      have hct : Continuous (fun δ : ℝ => arc r δ t) := by unfold arc; fun_prop
      have hpt : Tendsto (fun δ : ℝ => arc r δ t) (𝓝 0) (𝓝 r) := by
        simpa [arc] using hct.tendsto 0
      exact Complex.continuous_im.continuousAt.tendsto.comp
        (hL.self_of_nhds.1.tendsto.comp (hpt.mono_left nhdsWithin_le_nhds))
    have hinc (δ : ℝ) :
        (arcLog L n r δ 0).im - (arcLog L n r δ Real.pi).im =
          (L (arc r δ 0)).im - (L (arc r δ Real.pi)).im - (n : ℝ)*Real.pi := by
      simp [arcLog, Complex.mul_im, Complex.mul_re] <;> ring
    simp_rw [hinc]
    simpa using ((hl 0).sub (hl Real.pi)).sub_const ((n : ℝ)*Real.pi)

theorem pencil_upper_detour {F : ℂ → ℂ} {r : ℂ} (a b : ℝ) (hb : b ≠ 0)
    (n : ℕ) (hF : AnalyticAt ℂ F r)
    (hm : analyticOrderAt F r = ((n+1 : ℕ) : ℕ∞)) :
    ∃ l : ℝ → ℝ → ℂ,
      (∀ᶠ δ in 𝓝[>] (0 : ℝ), Continuous (l δ) ∧
        ∀ t, Complex.exp (l δ t) = pencil a b F (arc r δ t)) ∧
      Tendsto (fun δ => (l δ 0).im - (l δ Real.pi).im)
        (𝓝[>] 0) (𝓝 (-((n : ℝ)*Real.pi))) := by
  obtain ⟨g, hg, hg₀, hf⟩ := hF.analyticOrderAt_eq_natCast.mp hm
  simp only [smul_eq_mul] at hf
  obtain ⟨hH, hH₀, he⟩ := one_root_factor a b hb n hg hg₀ hf
  exact upper_detour n hH hH₀ he

end
end BoundaryPencil
```
