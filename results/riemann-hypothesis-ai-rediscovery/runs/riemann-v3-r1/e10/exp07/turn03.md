```lean
open Complex Metric Set Filter
open scoped Topology ComplexConjugate

theorem packet_logDeriv_germ {f : ℂ → ℂ} {p : ℂ}
    (hf : AnalyticAt ℂ f p) (hn : ¬ ∀ᶠ z in 𝓝 p, f z = 0) :
    ∃ (m : ℕ) (g : ℂ → ℂ), analyticOrderAt f p = ↑m ∧
      AnalyticAt ℂ g p ∧ g p ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] p, logDeriv f z = (m : ℂ) / (z - p) + logDeriv g z := by
  obtain ⟨m, g, hg, hgp, he⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  refine ⟨m, g, hf.analyticOrderAt_eq_natCast.mpr ⟨g, hg, hgp, he⟩, hg, hgp, ?_⟩
  have H : f =ᶠ[𝓝 p] (fun z => (z - p)^m * g z) := by
    simpa only [smul_eq_mul] using he
  have H' : ∀ᶠ z in 𝓝 p, f =ᶠ[𝓝 z] (fun w => (w - p)^m * g w) :=
    eventually_eventually_nhds.mpr H
  have Gn : ∀ᶠ z in 𝓝 p, g z ≠ 0 := hg.continuousAt.eventually_ne hgp
  filter_upwards [H'.filter_mono nhdsWithin_le_nhds,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    Gn.filter_mono nhdsWithin_le_nhds,
    show ∀ᶠ z : ℂ in 𝓝[≠] p, z ≠ p from self_mem_nhdsWithin] with z hE hA hG hzp
  have hd : HasDerivAt (fun w : ℂ => w - p) 1 z := (hasDerivAt_id z).sub_const p
  have hD := ((hd.pow m).mul hA.differentiableAt.hasDerivAt).congr_of_eventuallyEq hE
  change deriv f z / f z = (m : ℂ) / (z - p) + deriv g z / g z
  rw [hD.deriv, hE.eq_of_nhds]
  cases m with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_sub_one, mul_one, pow_succ (z - p) k]
    field_simp [hG, sub_ne_zero.mpr hzp] <;> ring

theorem packet_weighted_local_circle {f W : ℂ → ℂ} {p : ℂ}
    (hf : AnalyticAt ℂ f p) (hn : ¬ ∀ᶠ z in 𝓝 p, f z = 0)
    (hW : AnalyticAt ℂ W p) :
    ∃ (m : ℕ) (r : ℝ), analyticOrderAt f p = ↑m ∧ 0 < r ∧
      ∀ R : ℝ, 0 < R → R < r →
        (2 * (Real.pi : ℂ) * I)⁻¹ •
          circleIntegral (fun z => W z * logDeriv f z) p R = (m : ℂ) * W p := by
  obtain ⟨m, g, hm, hg, hgp, he⟩ := packet_logDeriv_germ hf hn
  let U (z : ℂ) := W z * ((m : ℂ) + (z - p) * logDeriv g z)
  have hL : AnalyticAt ℂ (logDeriv g) p := hg.deriv.div hg hgp
  have hU : AnalyticAt ℂ U p :=
    hW.mul (analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hL))
  obtain ⟨d, hd, hreg⟩ := Metric.eventually_nhds_iff.mp hU.eventually_analyticAt
  obtain ⟨e, hepos, hlog⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
  refine ⟨m, min d e, hm, lt_min hd hepos, fun R hR hsmall => ?_⟩
  have ha (z : ℂ) (hz : z ∈ closedBall p R) : AnalyticAt ℂ U z :=
    hreg ((mem_closedBall.mp hz).trans_lt (lt_min_iff.mp hsmall).1)
  have hC := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (f := U) (s := (∅ : Set ℂ)) Set.countable_empty
    (show p ∈ ball p R from mem_ball_self hR)
    (fun z hz => (ha z hz).continuousAt.continuousWithinAt)
    (fun z hz => (ha z (ball_subset_closedBall hz.1)).differentiableAt)
  have hb : EqOn (fun z => W z * logDeriv f z) (fun z => (z-p)⁻¹ • U z) (sphere p R) := by
    intro z hz
    have hdist := mem_sphere.mp hz
    have hzp : z ≠ p := by
      intro h
      rw [h, dist_self] at hdist
      linarith
    have h := hlog (hdist.trans_lt (lt_min_iff.mp hsmall).2) hzp
    simp only [h, U, smul_eq_mul]
    field_simp [sub_ne_zero.mpr hzp] <;> ring
  rw [circleIntegral.integral_congr hR.le hb, hC]
  simp [U, mul_comm]

theorem packet_zeta_local_circle {W : ℂ → ℂ} {p : ℂ} (hp : p.re < 1)
    (hW : AnalyticAt ℂ W p) :
    ∃ (m : ℕ) (r : ℝ), analyticOrderAt riemannZeta p = ↑m ∧ 0 < r ∧
      ∀ R : ℝ, 0 < R → R < r →
        (2 * (Real.pi : ℂ) * I)⁻¹ •
          circleIntegral (fun z => W z * logDeriv riemannZeta z) p R = (m : ℂ) * W p := by
  have ho : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
  have hd : DifferentiableOn ℂ riemannZeta {z : ℂ | z.re < 1} := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_riemannZeta
    rintro rfl
    simpa using hz
  apply packet_weighted_local_circle ((hd.analyticOnNhd ho) p hp) _ hW
  intro he
  have H := (he.filter_mono nhdsWithin_le_nhds).and (zeta_punctured_nonzero_left hp)
  obtain ⟨z, hz, hn⟩ := H.exists
  exact hn hz
```
