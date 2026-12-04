```lean
namespace PencilSegment

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

def pencil (c : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℂ :=
  (F x : ℂ) - ((c * deriv F x : ℝ) : ℂ) * Complex.I

private def speed (c : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  c * ((deriv F x)^2 - F x * deriv (deriv F) x) /
    ((F x)^2 + (c * deriv F x)^2)

private theorem den_ne (u v : ℝ) (hu : u ≠ 0) : u^2 + v^2 ≠ 0 := by
  have hp : 0 < u^2 := by positivity
  exact (add_pos_of_pos_of_nonneg hp (sq_nonneg v)).ne'

private theorem pencil_speed (c : ℝ) {F : ℝ → ℝ} {x : ℝ}
    (hf : AnalyticAt ℝ F x) :
    (deriv (pencil c F) x / pencil c F x).im = speed c F x := by
  have ofR {g : ℝ → ℝ} {w : ℝ} (h : HasDerivAt g w x) :
      HasDerivAt (fun t => (g t : ℂ)) (w : ℂ) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h
  have hd : HasDerivAt (pencil c F)
      (Complex.ofReal (deriv F x) - Complex.ofReal (c * deriv (deriv F) x) * Complex.I) x :=
    (ofR hf.differentiableAt.hasDerivAt).sub
      ((ofR (hf.deriv.differentiableAt.hasDerivAt.const_mul c)).mul_const Complex.I)
  rw [hd.deriv]
  simp [pencil, speed, div_eq_mul_inv, Complex.inv_re, Complex.inv_im,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, pow_two] <;> ring

private theorem phase_deriv (c : ℝ) {F : ℝ → ℝ} {x : ℝ}
    (hf : AnalyticAt ℝ F x) (hx : F x ≠ 0) :
    HasDerivAt (fun t => -Real.arctan (c * (deriv F t / F t))) (speed c F x) x := by
  have hd := ((Real.hasDerivAt_arctan (c * (deriv F x / F x))).comp x
    ((hf.deriv.differentiableAt.hasDerivAt.div hf.differentiableAt.hasDerivAt hx).const_mul c)).neg
  have hs : 1 + (c * (deriv F x / F x))^2 =
      ((F x)^2 + (c * deriv F x)^2) / (F x)^2 := by
    field_simp [hx] <;> ring
  have hn := den_ne (F x) (c * deriv F x) hx
  convert hd using 1 <;> first
    | rfl
    | (dsimp only [speed]; simp only [hs]; field_simp [hx, hn] <;> ring)

private theorem straight_piece (c : ℝ) {F : ℝ → ℝ} {u v : ℝ}
    (hf : ∀ x ∈ uIcc u v, AnalyticAt ℝ F x) (hn : ∀ x ∈ uIcc u v, F x ≠ 0) :
    (∫ x in u..v, (deriv (pencil c F) x / pencil c F x).im) =
      -Real.arctan (c * (deriv F v / F v)) + Real.arctan (c * (deriv F u / F u)) := by
  have hcont : ContinuousOn (speed c F) (uIcc u v) := by
    intro x hx
    have h := hf x hx
    apply ContinuousAt.continuousWithinAt
    exact (continuousAt_const.mul ((h.deriv.continuousAt.pow 2).sub
      (h.continuousAt.mul h.deriv.deriv.continuousAt))).div
      ((h.continuousAt.pow 2).add ((continuousAt_const.mul h.deriv.continuousAt).pow 2))
      (den_ne _ _ (hn x hx))
  calc
    _ = ∫ x in u..v, speed c F x :=
      intervalIntegral.integral_congr (fun x hx => pencil_speed c (hf x hx))
    _ = _ := by
      simpa only [sub_neg_eq_add] using
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x hx => phase_deriv c (hf x hx) (hn x hx)) hcont.intervalIntegrable)

private theorem scaled_log_deriv {F : ℝ → ℝ} {r : ℝ} {m : ℕ}
    (hf : AnalyticAt ℝ F r) (hm : analyticOrderAt F r = ((m+1 : ℕ) : ℕ∞)) :
    Tendsto (fun x => (x-r) * (deriv F x / F x)) (𝓝[≠] r) (𝓝 ((m : ℝ)+1)) := by
  obtain ⟨g, hg, hunit, he⟩ := hf.analyticOrderAt_eq_natCast.mp hm
  have heq : F =ᶠ[𝓝 r] (fun z : ℝ => (z-r)^(m+1) * g z) := by
    change ∀ᶠ z in 𝓝 r, F z = (z-r)^(m+1) * g z
    filter_upwards [he] with z hz
    simpa only [smul_eq_mul] using hz
  have hdeq : deriv F =ᶠ[𝓝 r] deriv (fun z : ℝ => (z-r)^(m+1) * g z) :=
    heq.deriv
  have hreg : ContinuousAt
      (fun x : ℝ => ((m : ℝ)+1) + (x-r) * (deriv g x / g x)) r :=
    continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul
      (hg.deriv.continuousAt.div hg.continuousAt hunit))
  have hlim : Tendsto (fun x : ℝ => ((m : ℝ)+1) + (x-r) * (deriv g x / g x))
      (𝓝 r) (𝓝 ((m : ℝ)+1)) := by
    simpa only [sub_self, zero_mul, add_zero] using hreg.tendsto
  have hgn : ∀ᶠ x in 𝓝 r, g x ≠ 0 :=
    hg.continuousAt.tendsto.eventually (eventually_ne_nhds hunit)
  have hdata : ∀ᶠ x in 𝓝 r,
      F x = (x-r)^(m+1) * g x ∧
      deriv F x = deriv (fun z : ℝ => (z-r)^(m+1) * g z) x ∧
      AnalyticAt ℝ g x ∧ g x ≠ 0 := by
    filter_upwards [heq, hdeq, hg.eventually_analyticAt, hgn] with x h₁ h₂ h₃ h₄
    exact ⟨h₁, h₂, h₃, h₄⟩
  have hpun : ∀ᶠ x in 𝓝[≠] r, x ≠ r := self_mem_nhdsWithin
  apply (hlim.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [hpun, hdata.filter_mono nhdsWithin_le_nhds] with x hxr hx
  obtain ⟨hfe, hde, hga, hnx⟩ := hx
  have ht : HasDerivAt (fun y : ℝ => y-r) 1 x := by
    simpa using (hasDerivAt_id x).sub_const r
  have hd : deriv (fun z : ℝ => (z-r)^(m+1) * g z) x =
      (x-r)^m * (((m : ℝ)+1) * g x + (x-r) * deriv g x) := by
    calc
      _ = _ := ((ht.pow (m+1)).mul hga.differentiableAt.hasDerivAt).deriv
      _ = _ := by simp [pow_succ] <;> ring
  have ht₀ := sub_ne_zero.mpr hxr
  change ((m : ℝ)+1) + (x-r) * (deriv g x / g x) = (x-r) * (deriv F x / F x)
  rw [hde, hd, hfe, pow_succ]
  field_simp [ht₀, hnx, pow_ne_zero m ht₀] <;> ring

private theorem order_of_side {F : ℝ → ℝ} {r : ℝ} {l : Filter ℝ} [NeBot l]
    {u : ℝ → ℝ} (hf : AnalyticAt ℝ F r) (hz : F r = 0)
    (ht : Tendsto u l (𝓝[≠] r)) (hn : ∀ᶠ d in l, F (u d) ≠ 0) :
    ∃ m : ℕ, analyticOrderAt F r = ((m+1 : ℕ) : ℕ∞) := by
  have htop : analyticOrderAt F r ≠ ⊤ := by
    intro he
    have h := (ht.mono_right nhdsWithin_le_nhds).eventually (analyticOrderAt_eq_top.mp he)
    obtain ⟨d, h₀, h₁⟩ := (h.and hn).exists
    exact h₁ h₀
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℕ∞) = analyticOrderAt F r :=
    WithTop.ne_top_iff_exists.mp htop
  cases k with
  | zero =>
    have h₀ : analyticOrderAt F r = 0 := by simpa using hk.symm
    rcases analyticOrderAt_eq_zero.mp h₀ with h | h
    · exact (h hf).elim
    · exact (h hz).elim
  | succ k => exact ⟨k, hk.symm⟩

private theorem arctan_of_scaled {q : ℝ → ℝ} {C : ℝ} (hc : 0 < C)
    (hq : Tendsto (fun d => d * q d) (𝓝[>] 0) (𝓝 C)) :
    Tendsto (fun d => Real.arctan (q d)) (𝓝[>] 0) (𝓝 (Real.pi/2)) := by
  have hid : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  have ht : Tendsto q (𝓝[>] 0) atTop := by
    apply tendsto_atTop.mpr
    intro b
    have hb : Tendsto (fun d : ℝ => b*d) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using hid.const_mul b
    filter_upwards [hp, (tendsto_order.mp hq).1 (C/2) (half_lt_self hc),
      (tendsto_order.mp hb).2 (C/2) (half_pos hc)] with d hd h₁ h₂
    by_contra! hbad
    have hm := mul_le_mul_of_nonneg_left hbad.le hd.le
    linarith only [hm, h₁, h₂]
  exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ht

/-- The straight part of the pencil contour gains exactly π between consecutive
real zeros, regardless of either endpoint's multiplicity. -/
theorem between_consecutive_zeros (c : ℝ) (hc : 0 < c) {F : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ∀ x ∈ Icc a b, AnalyticAt ℝ F x)
    (ha : F a = 0) (hb : F b = 0) (hn : ∀ x ∈ Ioo a b, F x ≠ 0) :
    Tendsto (fun d : ℝ => ∫ x in a+d..b-d,
      (deriv (pencil c F) x / pencil c F x).im) (𝓝[>] 0) (𝓝 Real.pi) := by
  let q := fun x => c * (deriv F x / F x)
  have hid : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  have hl : Tendsto (fun d : ℝ => a+d) (𝓝[>] 0) (𝓝[≠] a) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [add_zero] using hid.const_add a
    · filter_upwards [hp] with d hd
      change a+d ≠ a
      exact ne_of_gt (by linarith)
  have hr : Tendsto (fun d : ℝ => b-d) (𝓝[>] 0) (𝓝[≠] b) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hconst : Tendsto (fun _ : ℝ => b) (𝓝[>] 0) (𝓝 b) := tendsto_const_nhds
      simpa only [sub_zero] using hconst.sub hid
    · filter_upwards [hp] with d hd
      change b-d ≠ b
      exact ne_of_lt (by linarith)
  have hi : ∀ᶠ d : ℝ in 𝓝[>] 0,
      a+d ∈ Ioo a b ∧ b-d ∈ Ioo a b ∧ a+d ≤ b-d := by
    filter_upwards [hp, (tendsto_order.mp hid).2 ((b-a)/2) (by linarith)] with d hd hd'
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
  have hA := hf a ⟨le_rfl, hab.le⟩
  have hB := hf b ⟨hab.le, le_rfl⟩
  obtain ⟨m, hm⟩ := order_of_side hA ha hl (hi.mono fun d h => hn _ h.1)
  obtain ⟨n, hne⟩ := order_of_side hB hb hr (hi.mono fun d h => hn _ h.2.1)
  have hL : Tendsto (fun d : ℝ => d * q (a+d)) (𝓝[>] 0) (𝓝 (c*((m : ℝ)+1))) := by
    apply (((scaled_log_deriv hA hm).comp hl).const_mul c).congr'
    filter_upwards with d
    dsimp [q, Function.comp_def]
    ring
  have hR : Tendsto (fun d : ℝ => d * -q (b-d)) (𝓝[>] 0) (𝓝 (c*((n : ℝ)+1))) := by
    apply (((scaled_log_deriv hB hne).comp hr).const_mul c).congr'
    filter_upwards with d
    dsimp [q, Function.comp_def]
    ring
  have h₁ := arctan_of_scaled (q := fun d => q (a+d)) (by positivity) hL
  have h₂ := arctan_of_scaled (q := fun d => -q (b-d)) (by positivity) hR
  have hlim : Tendsto (fun d : ℝ => -Real.arctan (q (b-d)) + Real.arctan (q (a+d)))
      (𝓝[>] 0) (𝓝 Real.pi) := by
    simpa only [Real.arctan_neg, show Real.pi/2 + Real.pi/2 = Real.pi by ring] using h₂.add h₁
  apply hlim.congr'
  filter_upwards [hi] with d hd
  have hsub {x : ℝ} (hx : x ∈ uIcc (a+d) (b-d)) : x ∈ Ioo a b := by
    rw [uIcc_of_le hd.2.2] at hx
    exact ⟨hd.1.1.trans_le hx.1, hx.2.trans_lt hd.2.1.2⟩
  exact (straight_piece (u := a+d) (v := b-d) c
    (fun x hx => hf x ⟨(hsub hx).1.le, (hsub hx).2.le⟩)
    (fun x hx => hn x (hsub hx))).symm

end
end PencilSegment
```
