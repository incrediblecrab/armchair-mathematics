```lean
open Complex Metric Set Filter
open scoped Topology ComplexConjugate

theorem packet_logDeriv_germ {f : ℂ → ℂ} {p : ℂ}
    (hf : AnalyticAt ℂ f p) (hn : ¬ ∀ᶠ z in 𝓝 p, f z = 0) :
    ∃ (m : ℕ) (g : ℂ → ℂ), analyticOrderAt f p = ↑m ∧
      AnalyticAt ℂ g p ∧ g p ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] p, logDeriv f z = (m : ℂ) / (z - p) + logDeriv g z := by
  obtain ⟨m, g, hg, hgp, he⟩ := hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  refine ⟨m, g, hf.analyticOrderAt_eq_natCast.mpr ⟨g, hg, hgp, he⟩, hg, hgp, ?_⟩
  have H : f =ᶠ[𝓝 p] (fun z => (z - p)^m * g z) := by
    change ∀ᶠ z in 𝓝 p, f z = (z - p)^m * g z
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
    simp only [Pi.pow_apply, Nat.succ_sub_one, mul_one, pow_succ (z - p) k]
    field_simp [hG, sub_ne_zero.mpr hzp] <;> ring

theorem packet_zeta_analytic_left {p : ℂ} (hp : p.re < 1) :
    AnalyticAt ℂ riemannZeta p := by
  have ho : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
  have hd : DifferentiableOn ℂ riemannZeta {z : ℂ | z.re < 1} := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_riemannZeta
    rintro rfl
    simpa using hz
  exact hd.analyticOnNhd ho p hp

theorem packet_zeta_not_null {p : ℂ} (hp : p.re < 1) :
    ¬ ∀ᶠ z in 𝓝 p, riemannZeta z = 0 := by
  intro he
  have H := (he.filter_mono nhdsWithin_le_nhds).and (zeta_punctured_nonzero_left hp)
  obtain ⟨z, hz, hn⟩ := H.exists
  exact hn hz

theorem packet_zeta_local_circle {W : ℂ → ℂ} {p : ℂ} (hp : p.re < 1)
    (hW : AnalyticAt ℂ W p) :
    ∃ (m : ℕ) (r : ℝ), analyticOrderAt riemannZeta p = ↑m ∧ 0 < r ∧
      ∀ R : ℝ, 0 < R → R < r →
        (2 * (Real.pi : ℂ) * I)⁻¹ •
          circleIntegral (fun z => W z * logDeriv riemannZeta z) p R = (m : ℂ) * W p := by
  obtain ⟨m, g, hm, hg, hgp, he⟩ :=
    packet_logDeriv_germ (packet_zeta_analytic_left hp) (packet_zeta_not_null hp)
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
    (f := U) (s := (∅ : Set ℂ)) Set.countable_empty (mem_ball_self hR : p ∈ ball p R)
    (fun z hz => (ha z hz).continuousAt.continuousWithinAt)
    (fun z hz => (ha z (ball_subset_closedBall hz.1)).differentiableAt)
  have hb : EqOn (fun z => W z * logDeriv riemannZeta z)
      (fun z => (z-p)⁻¹ • U z) (sphere p R) := by
    intro z hz
    have hdist := mem_sphere.mp hz
    have hzp : z ≠ p := by rintro rfl; rw [dist_self] at hdist; linarith
    have h := hlog (hdist.trans_lt (lt_min_iff.mp hsmall).2) hzp
    simp only [h, U, smul_eq_mul]
    field_simp [sub_ne_zero.mpr hzp] <;> ring
  rw [circleIntegral.integral_congr hR.le hb, hC]
  simp [U, mul_comm]

theorem packet_remove_finite {D : Set ℂ} (S : Finset ℂ) (F : ℂ → ℂ)
    (haway : ∀ z ∈ D, z ∉ S → AnalyticAt ℂ F z)
    (hloc : ∀ p ∈ S, ∃ G : ℂ → ℂ, AnalyticAt ℂ G p ∧ F =ᶠ[𝓝[≠] p] G) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G D ∧ ∀ z ∉ S, G z = F z := by
  classical
  let G (z : ℂ) := if hz : z ∈ S then (hloc z hz).choose z else F z
  have avoid (T : Finset ℂ) {z : ℂ} (hz : z ∉ T) : ∀ᶠ w in 𝓝 z, w ∉ T :=
    T.finite_toSet.isClosed.isOpen_compl.mem_nhds hz
  refine ⟨G, ?_, fun z hz => by simp [G, hz]⟩
  intro z hz
  by_cases h : z ∈ S
  · obtain ⟨hA, hE⟩ := (hloc z h).choose_spec
    have HE : G =ᶠ[𝓝 z] (hloc z h).choose := by
      filter_upwards [avoid (S.erase z) (by simp : z ∉ S.erase z),
        eventually_nhdsWithin_iff.mp hE] with w hw he
      by_cases hwz : w = z
      · subst w
        simp [G, h]
      · have ho : w ∉ S := fun hS => hw (Finset.mem_erase.mpr ⟨hwz, hS⟩)
        simpa [G, ho] using he hwz
    first | exact hA.congr HE.symm | exact hA.congr HE | exact HE.analyticAt_iff.mpr hA
  · have HE : G =ᶠ[𝓝 z] F := (avoid S h).mono (fun w hw => by simp [G, hw])
    have hA := haway z hz h
    first | exact hA.congr HE.symm | exact hA.congr HE | exact HE.analyticAt_iff.mpr hA

noncomputable def packetMultiplicity (p : ℂ) : ℕ :=
  (analyticOrderAt riemannZeta p).toNat

theorem packet_principal_sum_analytic (m : ℂ → ℕ) (A : Finset ℂ) {z : ℂ} (hz : z ∉ A) :
    AnalyticAt ℂ (fun w => ∑ q ∈ A, (m q : ℂ) / (w-q)) z := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) z)
  | @insert a A ha ih =>
    simp only [Finset.mem_insert, not_or] at hz
    simp only [Finset.sum_insert ha]
    exact (analyticAt_const.div (analyticAt_id.sub analyticAt_const)
      (sub_ne_zero.mpr hz.1)).add (ih hz.2)

theorem packet_zeta_regular_part {D : Set ℂ} (S : Finset ℂ)
    (hD : ∀ z ∈ D, z.re < 1) (hS : ∀ p ∈ S, p ∈ D)
    (hn : ∀ z ∈ D, z ∉ S → riemannZeta z ≠ 0) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G D ∧ ∀ z ∉ S,
      G z = logDeriv riemannZeta z - ∑ p ∈ S, (packetMultiplicity p : ℂ) / (z-p) := by
  classical
  apply packet_remove_finite S
  · intro z hz hzS
    have ha := packet_zeta_analytic_left (hD z hz)
    have hL : AnalyticAt ℂ (logDeriv riemannZeta) z := ha.deriv.div ha (hn z hz hzS)
    exact hL.sub (packet_principal_sum_analytic packetMultiplicity S hzS)
  · intro p hp
    have hr := hD p (hS p hp)
    obtain ⟨m, g, hm, hg, hgp, he⟩ :=
      packet_logDeriv_germ (packet_zeta_analytic_left hr) (packet_zeta_not_null hr)
    have hM : packetMultiplicity p = m := by simp [packetMultiplicity, hm]
    have hL : AnalyticAt ℂ (logDeriv g) p := hg.deriv.div hg hgp
    refine ⟨_, hL.sub (packet_principal_sum_analytic packetMultiplicity (S.erase p)
      (by simp : p ∉ S.erase p)), ?_⟩
    filter_upwards [he] with z hz
    change logDeriv riemannZeta z - ∑ q ∈ S, (packetMultiplicity q : ℂ) / (z-q) =
      logDeriv g z - ∑ q ∈ S.erase p, (packetMultiplicity q : ℂ) / (z-q)
    rw [← Finset.add_sum_erase S (fun q => (packetMultiplicity q : ℂ) / (z-q)) hp, hz, hM]
    ring

#find ContinuousOn _ _ → CircleIntegrable _ _ _
```
