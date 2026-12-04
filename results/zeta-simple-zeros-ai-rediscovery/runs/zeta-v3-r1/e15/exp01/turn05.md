```lean
namespace BoundaryPencil

open Filter Topology Set
noncomputable section

def pencil (a b : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  a * F z - Complex.I * b * deriv F z

def jet (n : ℕ) (r : ℂ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((n : ℂ) + 1) * g z + (z-r) * deriv g z

def unitFactor (a b : ℝ) (n : ℕ) (r : ℂ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  a * (z-r) * g z - Complex.I * b * jet n r g z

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
  have hlog := (Complex.hasDerivAt_log hq).continuousAt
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

namespace BoundaryPhase

open Filter Topology Set BoundaryPencil
noncomputable section

def slope (F : ℂ → ℂ) (t : ℝ) : ℝ := (deriv F (t : ℂ) / F (t : ℂ)).re

def theta (c : ℝ) (F : ℂ → ℂ) (t : ℝ) : ℝ := -Real.arctan (c * slope F t)

private theorem pole_atTop {f : ℝ → ℝ} {q : ℝ} (hq : 0 < q)
    (h : Tendsto (fun δ => δ * f δ) (𝓝[>] 0) (𝓝 q)) :
    Tendsto f (𝓝[>] 0) atTop := by
  have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  apply tendsto_atTop.2
  intro M
  have he := (tendsto_order.mp (h.sub (hid.mul_const M))).1 0 (by simpa using hq)
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  filter_upwards [he, hp] with δ hd hδ
  change 0 < δ * f δ - δ * M at hd
  by_contra! hbad
  linarith only [mul_le_mul_of_nonneg_left hbad.le hδ.le, hd]

theorem theta_sides {F J : ℂ → ℂ} {r c : ℝ} (hc : 0 < c)
    (hJ : ContinuousAt J (r : ℂ)) (hp : 0 < (J (r : ℂ)).re)
    (he : ∀ᶠ z in 𝓝 (r : ℂ), z ≠ (r : ℂ) →
      (z-r) * (deriv F z / F z) = J z) :
    Tendsto (fun δ => theta c F (r-δ)) (𝓝[>] 0) (𝓝 (Real.pi/2)) ∧
    Tendsto (fun δ => theta c F (r+δ)) (𝓝[>] 0) (𝓝 (-(Real.pi/2))) := by
  have side (s : ℝ) (hs : s ≠ 0) :
      Tendsto (fun δ => s * (c * slope F (r+s*δ))) (𝓝[>] 0) atTop := by
    let x := fun δ : ℝ => ((r + s*δ : ℝ) : ℂ)
    have hxcont : Continuous x := by dsimp [x]; fun_prop
    have ht₀ : Tendsto x (𝓝 0) (𝓝 (r : ℂ)) := by simpa [x] using hxcont.tendsto 0
    have ht : Tendsto x (𝓝[>] 0) (𝓝 (r : ℂ)) := ht₀.mono_left nhdsWithin_le_nhds
    have hj : Tendsto (fun δ => (J (x δ)).re) (𝓝[>] 0) (𝓝 (J (r : ℂ)).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp (hJ.tendsto.comp ht)
    apply pole_atTop (mul_pos hc hp)
    apply (hj.const_mul c).congr'
    have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    filter_upwards [ht.eventually he, hpos] with δ hδ hd
    have hne : r + s*δ ≠ r := fun h => (mul_ne_zero hs hd.ne') (by linarith only [h])
    have hn : x δ ≠ (r : ℂ) := by
      change ((r + s*δ : ℝ) : ℂ) ≠ (r : ℂ)
      exact_mod_cast hne
    have hr : (s*δ) * (deriv F (x δ) / F (x δ)).re = (J (x δ)).re := by
      simpa only [x, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, sub_self, zero_mul, sub_zero, add_sub_cancel_left]
        using congrArg Complex.re (hδ hn)
    change c * (J (x δ)).re = δ * (s * (c * slope F (r+s*δ)))
    rw [← hr]
    dsimp [slope, x]
    ring
  have ha := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  constructor
  · simpa [theta, Function.comp_def, sub_eq_add_neg, Real.arctan_neg] using
      ha.comp (side (-1) (by norm_num))
  · simpa [theta, Function.comp_def] using (ha.comp (side 1 one_ne_zero)).neg

theorem straight_log {u v : ℝ} (huv : u ≤ v) (f d : ℝ → ℝ)
    (hf : ContinuousOn f (Icc u v)) (hd : ContinuousOn d (Icc u v))
    (hn : ∀ t ∈ Icc u v, f t ≠ 0) :
    ∃ L : ℝ → ℂ, ContinuousOn L (Icc u v) ∧
      (∀ t ∈ Icc u v, Complex.exp (L t) = (f t : ℂ) - Complex.I * (d t : ℂ)) ∧
      (L v).im - (L u).im = -Real.arctan (d v / f v) - (-Real.arctan (d u / f u)) := by
  let q := fun t => f t / f u
  let w := fun t => (1 : ℂ) - Complex.I * ((d t / f t : ℝ) : ℂ)
  have hu₀ := hn u ⟨le_rfl, huv⟩
  have hq : ContinuousOn q (Icc u v) := hf.div_const _
  have hqu : q u = 1 := div_self hu₀
  have hpos (t : ℝ) (ht : t ∈ Icc u v) : 0 < q t := by
    by_contra! hle
    have hsub : Icc u t ⊆ Icc u v := fun x hx => ⟨hx.1, hx.2.trans ht.2⟩
    have hz : (0 : ℝ) ∈ q '' Icc u t :=
      intermediate_value_Icc' ht.1 (hq.mono hsub) ⟨hle, by rw [hqu]; norm_num⟩
    obtain ⟨x, hx, hx₀⟩ := hz
    exact (div_ne_zero (hn x (hsub hx)) hu₀) hx₀
  have hw : ContinuousOn w (Icc u v) :=
    continuousOn_const.sub (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn (hd.div hf hn)))
  have hre (t : ℝ) : (w t).re = 1 := by simp [w, Complex.mul_re]
  have hsl (t : ℝ) : w t ∈ Complex.slitPlane := Or.inl (by rw [hre]; norm_num)
  have hw₀ (t : ℝ) : w t ≠ 0 := by
    intro hz
    have h := hre t
    simp [hz] at h
  have hang (t : ℝ) : (Complex.log (w t)).im = -Real.arctan (d t / f t) := by
    have hr : 0 < (w t).re := by rw [hre]; norm_num
    calc
      _ = (w t).arg := by
        first
        | exact Complex.log_im _
        | exact Complex.log_im
        | exact Complex.log_im (hw₀ t)
        | solve | simp [Complex.log, Complex.mul_im]
        | exact?
      _ = Real.arctan ((w t).im / (w t).re) := by
        first | exact Complex.arg_of_re_pos hr | exact?
      _ = _ := by simp [w, Complex.mul_re, Complex.mul_im, Real.arctan_neg]
  let L := fun t => ((Real.log (q t) : ℝ) : ℂ) + Complex.log (f u : ℂ) + Complex.log (w t)
  refine ⟨L, ?_, ?_, ?_⟩
  · intro t ht
    exact ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
      ((hq t ht).log (hpos t ht).ne')).add continuousWithinAt_const).add
      ((Complex.hasDerivAt_log (hsl t)).continuousAt.comp_continuousWithinAt (hw t ht))
  · intro t ht
    have hfu : (f u : ℂ) ≠ 0 := by exact_mod_cast hu₀
    have hft : (f t : ℂ) ≠ 0 := by exact_mod_cast hn t ht
    have hprod : (q t : ℂ) * (f u : ℂ) = (f t : ℂ) := by
      exact_mod_cast div_mul_cancel₀ (f t) hu₀
    dsimp only [L]
    rw [Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (hpos t ht),
      Complex.exp_log hfu, Complex.exp_log (hw₀ t), hprod]
    dsimp [w]
    push_cast
    field_simp [hft] <;> ring
  · simp only [L, Complex.add_im, Complex.ofReal_im, zero_add, hang]
    ring

theorem straight_pencil {u v a b : ℝ} (huv : u ≤ v) (ha : a ≠ 0)
    {F : ℂ → ℂ} {f d : ℝ → ℝ}
    (hf : ContinuousOn f (Icc u v)) (hd : ContinuousOn d (Icc u v))
    (hn : ∀ t ∈ Icc u v, f t ≠ 0)
    (hval : ∀ t ∈ Icc u v, F (t : ℂ) = (f t : ℂ))
    (hder : ∀ t ∈ Icc u v, deriv F (t : ℂ) = (d t : ℂ)) :
    ∃ L : ℝ → ℂ, ContinuousOn L (Icc u v) ∧
      (∀ t ∈ Icc u v, Complex.exp (L t) = pencil a b F (t : ℂ)) ∧
      (L v).im - (L u).im = theta (b/a) F v - theta (b/a) F u := by
  obtain ⟨L, hc, he, hi⟩ := straight_log huv (fun t => a * f t) (fun t => b * d t)
    (continuousOn_const.mul hf) (continuousOn_const.mul hd) (fun t ht => mul_ne_zero ha (hn t ht))
  have hθ (t : ℝ) (ht : t ∈ Icc u v) :
      theta (b/a) F t = -Real.arctan ((b*d t)/(a*f t)) := by
    simp only [theta, slope, hval t ht, hder t ht, ← Complex.ofReal_div, Complex.ofReal_re,
      div_mul_div_comm]
  refine ⟨L, hc, ?_, ?_⟩
  · intro t ht
    rw [he t ht]
    simp [pencil, hval t ht, hder t ht, mul_assoc]
  · rw [hθ v ⟨huv, le_rfl⟩, hθ u ⟨le_rfl, huv⟩]
    exact hi

def previous (r : ℕ → ℝ) (u δ : ℝ) : ℕ → ℝ
  | 0 => u
  | j+1 => r j + δ

def meshChange (θ : ℝ → ℝ) (r : ℕ → ℝ) (A : ℕ → ℝ → ℝ)
    (u v : ℝ) (k : ℕ) (δ : ℝ) : ℝ :=
  (∑ j ∈ Finset.range k, (θ (r j - δ) - θ (previous r u δ j) + A j δ))
    + θ v - θ (previous r u δ k)

theorem telescope (θ : ℝ → ℝ) (r : ℕ → ℝ) (A : ℕ → ℝ → ℝ) (u v δ : ℝ) (k : ℕ) :
    meshChange θ r A u v k δ = θ v - θ u +
      ∑ j ∈ Finset.range k, (θ (r j-δ) - θ (r j+δ) + A j δ) := by
  induction k with
  | zero => simp [meshChange, previous]
  | succ k ih =>
    unfold meshChange at ih ⊢
    have hp : previous r u δ (k+1) = r k + δ := rfl
    simp only [Finset.sum_range_succ, hp]
    linarith only [ih]

theorem mesh_limit (θ : ℝ → ℝ) (r : ℕ → ℝ) (A : ℕ → ℝ → ℝ) (n : ℕ → ℕ)
    (u v : ℝ) (k : ℕ)
    (hL : ∀ j ∈ Finset.range k, Tendsto (fun δ => θ (r j-δ)) (𝓝[>] 0) (𝓝 (Real.pi/2)))
    (hR : ∀ j ∈ Finset.range k, Tendsto (fun δ => θ (r j+δ)) (𝓝[>] 0) (𝓝 (-(Real.pi/2))))
    (hA : ∀ j ∈ Finset.range k, Tendsto (A j) (𝓝[>] 0) (𝓝 (-((n j : ℝ)*Real.pi)))) :
    Tendsto (meshChange θ r A u v k) (𝓝[>] 0)
      (𝓝 (θ v - θ u + Real.pi * ∑ j ∈ Finset.range k, (1-(n j : ℝ)))) := by
  have term (j : ℕ) (hj : j ∈ Finset.range k) :
      Tendsto (fun δ => θ (r j-δ) - θ (r j+δ) + A j δ) (𝓝[>] 0)
        (𝓝 (Real.pi * (1-(n j : ℝ)))) := by
    convert ((hL j hj).sub (hR j hj)).add (hA j hj) using 2 <;> ring
  have hs : Tendsto
      (fun δ => ∑ j ∈ Finset.range k, (θ (r j-δ) - θ (r j+δ) + A j δ)) (𝓝[>] 0)
      (𝓝 (∑ j ∈ Finset.range k, Real.pi * (1-(n j : ℝ)))) :=
    tendsto_finsetSum _ term
  change Tendsto (fun δ => meshChange θ r A u v k δ) _ _
  simp_rw [telescope]
  rw [Finset.mul_sum]
  exact tendsto_const_nhds.add hs

theorem finite_boundary {F : ℂ → ℂ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (r : ℕ → ℝ) (n : ℕ → ℕ) (u v : ℝ) (k : ℕ)
    (hf : ∀ j ∈ Finset.range k, AnalyticAt ℂ F (r j : ℂ))
    (hm : ∀ j ∈ Finset.range k, analyticOrderAt F (r j : ℂ) = ((n j + 1 : ℕ) : ℕ∞)) :
    ∃ l : ℕ → ℝ → ℝ → ℂ,
      (∀ j ∈ Finset.range k, ∀ᶠ δ in 𝓝[>] (0 : ℝ), Continuous (l j δ) ∧
        ∀ t, Complex.exp (l j δ t) = pencil a b F (arc (r j : ℂ) δ t)) ∧
      Tendsto (meshChange (theta (b/a) F) r (fun j δ => (l j δ 0).im - (l j δ Real.pi).im)
        u v k) (𝓝[>] 0) (𝓝 (theta (b/a) F v - theta (b/a) F u +
          Real.pi * ∑ j ∈ Finset.range k, (1 - (n j : ℝ)))) := by
  classical
  have hw (j : ℕ) : ∃ l : ℝ → ℝ → ℂ, j ∈ Finset.range k →
      (∀ᶠ δ in 𝓝[>] (0 : ℝ), Continuous (l δ) ∧
        ∀ t, Complex.exp (l δ t) = pencil a b F (arc (r j : ℂ) δ t)) ∧
      Tendsto (fun δ => (l δ 0).im - (l δ Real.pi).im)
        (𝓝[>] 0) (𝓝 (-((n j : ℝ)*Real.pi))) := by
    by_cases hj : j ∈ Finset.range k
    · obtain ⟨l, hl⟩ := pencil_upper_detour a b hb.ne' (n j) (hf j hj) (hm j hj)
      exact ⟨l, fun _ => hl⟩
    · exact ⟨fun _ _ => 0, fun h => (hj h).elim⟩
  choose l hl using hw
  have sides (j : ℕ) (hj : j ∈ Finset.range k) :
      Tendsto (fun δ => theta (b/a) F (r j-δ)) (𝓝[>] 0) (𝓝 (Real.pi/2)) ∧
      Tendsto (fun δ => theta (b/a) F (r j+δ)) (𝓝[>] 0) (𝓝 (-(Real.pi/2))) := by
    obtain ⟨J, hJ, hv, he⟩ := scaled_logDeriv_germ (n j) (hf j hj) (hm j hj)
    apply theta_sides (div_pos hb ha) hJ.continuousAt _ he
    rw [hv]
    simp <;> positivity
  exact ⟨l, fun j hj => (hl j hj).1,
    mesh_limit _ _ _ n u v k (fun j hj => (sides j hj).1) (fun j hj => (sides j hj).2)
      (fun j hj => (hl j hj).2)⟩

theorem weight_le_simple (n : ℕ → ℕ) (k : ℕ) :
    (∑ j ∈ Finset.range k, (1-(n j : ℝ))) ≤
      (((Finset.range k).filter (fun j => n j = 0)).card : ℝ) := by
  calc
    _ ≤ ∑ j ∈ Finset.range k, (if n j = 0 then (1 : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro j _
      split_ifs with h
      · simp [h]
      · have hh : (1 : ℝ) ≤ (n j : ℝ) := by
          exact_mod_cast (show 1 ≤ n j from Nat.pos_of_ne_zero h)
        linarith
    _ = _ := by rw [← Finset.sum_filter]; simp

theorem weight_le_zeta_count {T : ℝ} (hN : 0 < zeroCount T)
    (ρ : ℕ → ℂ) (hinj : Function.Injective ρ) (n : ℕ → ℕ) (k : ℕ)
    (hρ : ∀ j ∈ Finset.range k, ρ j ∈ nontrivialZerosUpTo T ∧ (ρ j).re = 1/2 ∧
      analyticOrderAt riemannZeta (ρ j) = ((n j + 1 : ℕ) : ℕ∞)) :
    (∑ j ∈ Finset.range k, (1 - (n j : ℝ))) ≤ (simpleCriticalZeroCount T : ℝ) := by
  classical
  let S : Set ℂ := {z : ℂ | IsNontrivialZero z ∧ z.re = 1/2 ∧
    0 < z.im ∧ z.im ≤ T ∧ analyticOrderAt riemannZeta z = 1}
  rw [zeroCount, finsum_mem_def] at hN
  have hf : (Function.support ((nontrivialZerosUpTo T).indicator zetaZeroOrder)).Finite := by
    by_contra hi
    exact (ne_of_gt hN) (finsum_of_not_hasFiniteSupport hi)
  have hS : S.Finite := hf.subset (by
    rintro z ⟨hz, _, hp, ht, ho⟩
    have hm : z ∈ nontrivialZerosUpTo T := ⟨hz, hp, ht⟩
    change (nontrivialZerosUpTo T).indicator zetaZeroOrder z ≠ 0
    rw [Set.indicator_of_mem hm]
    simp [zetaZeroOrder, ho])
  let s := (Finset.range k).filter (fun j => n j = 0)
  have hsub : s.image ρ ⊆ hS.toFinset := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hj', hn⟩ := Finset.mem_filter.mp hj
    obtain ⟨hm, hre, ho⟩ := hρ j hj'
    exact hS.mem_toFinset.mpr ⟨hm.1, hre, hm.2.1, hm.2.2, by simpa [hn] using ho⟩
  have hc : s.card ≤ simpleCriticalZeroCount T := by
    change s.card ≤ S.ncard
    rw [ncard_eq_toFinset_card S hS, ← Finset.card_image_of_injective s hinj]
    exact Finset.card_le_card hsub
  exact (weight_le_simple n k).trans (by exact_mod_cast hc)

end
end BoundaryPhase
```
